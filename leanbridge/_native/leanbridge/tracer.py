"""Compile an unbounded deterministic two-stack machine to ordinary equations.

A machine is a dict from (state, left_top, right_top) to
(next_state, left_action, right_action). Nonnegative integer state labels start
at 0. ACCEPT is terminal, missing entries reject. A positive stack code is a
sentinel 1 followed by its bits, with the low bit at the top. E denotes the
empty stack (code 1). The two input codes are the proposition and proof.

This is a general machine backend. It does not contain Lean's kernel.
For a fixed machine the table has one lane per step with enough bits for
the longest stack. Its width W is O(steps * peak_stack_bits). The template
size is independent of the trace. The encoder constructs a compact graph
with quasi-linear size in W via the shared bit-inclusion construction.
Materializing all graph values in binary can cost vastly more.
"""
from dataclasses import dataclass

from .circuit import Circuit
from .inclusion import inclusions
from .power import power

E, POP, KEEP, PUSH0, PUSH1 = -1, -1, 0, 1, 2
ACCEPT = -1


def _validate(machine):
    for (q, a, b), (r, u, v) in machine.items():
        if type(q) is not int or q < 0 or type(r) is not int or r < ACCEPT:
            raise ValueError("Expected nonnegative state labels and terminal ACCEPT")
        for top, action in ((a, u), (b, v)):
            if type(top) is not int or top not in (E, 0, 1):
                raise ValueError("Invalid stack top")
            if type(action) is not int or action not in (POP, KEEP, PUSH0, PUSH1):
                raise ValueError("Invalid stack action")
            if top == E and action == POP:
                raise ValueError("Cannot pop an empty stack")
    # Give each state a distinct small code, including unreachable states.
    labels = {0, ACCEPT}
    for (q, _, _), (r, _, _) in machine.items():
        labels.update((q, r))
    return {q: i for i, q in enumerate(sorted(labels))}


def _top(x):
    return E if x == 1 else x & 1


def _act(x, op):
    if op == KEEP:
        return x
    if op == POP:
        return x >> 1
    return (x << 1) | (op - PUSH0)


def _positive(x):
    if type(x) is not int or x <= 0:
        raise ValueError("Stack codes must be positive integers")


@dataclass
class Trace:
    initial: tuple
    steps: list
    final: tuple
    k: int

    @property
    def width(self):
        return (self.k + 3) * len(self.steps)


def run(machine, proposition, proof, max_steps=None):
    """Collect a finite accepting run. A timeout only affects this host call."""
    _positive(proposition)
    _positive(proof)
    codes = _validate(machine)
    x, y = proposition, proof
    q = 0
    steps = []
    # A=2^k, C=8A. Each pre-step stack x>1 has x=2(1+D)+top,
    # 0<=D<A. The largest value after a push is 4A+3 < C.
    bound = max(len(codes), len(machine)) >> 3
    while q != ACCEPT:
        if max_steps is not None and len(steps) >= max_steps:
            raise TimeoutError("Host simulation step limit reached")
        key = q, _top(x), _top(y)
        if key not in machine:
            raise ValueError("No transition for " + repr(key))
        steps.append((key, x, y))
        bound = max(bound, (x >> 1) - 1, (y >> 1) - 1)
        q, u, v = machine[key]
        x, y = _act(x, u), _act(y, v)
    return Trace((proposition, proof), steps, (x, y), bound.bit_length())


def _pack(words, bits):
    """Pack little-endian lanes using a balanced tree of shifts and additions."""
    while len(words) > 1:
        words = [a + (b << bits) for a, b in zip(words[::2], words[1::2])] + (
            words[-1:] if len(words) % 2 else [])
        bits *= 2
    return words[0]


def _rows(c, machine, codes, inputs, A, C, L, ones, trace):
    """Return the inclusion tests needed for a complete packed computation.

    For each transition use a column of selector bits X. Since C exceeds
    the rule count, sum X = ones enforces exactly one selection in every
    lane. A single shift identity per state/stack links the whole chain.
    """
    selectors, pairs = {}, []
    source = target = 0
    for key in sorted(machine):
        value = None
        if c.encoding:
            value = _pack([int(row[0] == key) for row in trace.steps], trace.k + 3)
        flag = selectors[key] = c.nat(value)
        pairs.append((flag, ones))
        source += codes[key[0]] * flag
        target += codes[machine[key][0]] * flag
    c.eq(sum(selectors.values()), ones)
    c.eq(C * target + codes[0], source + L * codes[ACCEPT])

    for side, initial in enumerate(inputs, 1):
        c.le(1, initial)
        c.lt(initial, C)
        pre = post = 0
        groups = {}
        for key, flag in selectors.items():
            group = key[side], machine[key][side]
            groups[group] = groups.get(group, 0) + flag
        for (top, op), active in groups.items():
            if top == E:
                old = active
            else:
                value = None
                if c.encoding:
                    value = _pack([
                        (row[side] >> 1) - 1
                        if (row[0][side], machine[row[0]][side]) == (top, op)
                        else 0 for row in trace.steps
                    ], trace.k + 3)
                tail = c.nat(value)
                pairs.append((tail, (A - 1) * active))
                popped = active + tail
                old = 2 * popped + top * active
            if op == KEEP:
                new = old
            elif op == POP:
                new = popped
            else:
                new = 2 * old + (op - PUSH0) * active
            pre += old
            post += new
        last = c.nat(trace.final[side-1] if c.encoding else None)
        c.eq(C * post + initial, pre + L * last)
    return pairs


def _bits(c, word, count):
    """Constrain a natural to a fixed number of bits via a balanced tree."""
    if c.encoding:
        x = c.small(word)
        if not 0 <= x < 1 << count:
            raise ArithmeticError("Word exceeds direct branch width")
        octets = x.to_bytes((count+7)//8, "little")
    digits = []
    for i in range(count):
        digit = c.nat((octets[i//8] >> (i%8)) & 1 if c.encoding else None)
        c.eq(digit*digit, digit)
        digits.append(digit)
    level = digits
    radix = c.nat(2)
    c.eq(radix, 2)
    while len(level) > 1:
        level = [a + radix*b for a, b in zip(level[::2], level[1::2])] + (
            level[-1:] if len(level) % 2 else [])
        if len(level) > 1:
            radix = radix * radix
    c.eq(level[0], word)
    return digits


def _direct_power(c, exponent, count):
    """Binary exponentiation with exactly count.bit_length() selector bits."""
    c.le(exponent, count)
    value = c.expr(1)
    for bit in reversed(_bits(c, exponent, count.bit_length())):
        value = value * value * (1 + bit)
    return value


def _direct_inclusions(c, pairs, count):
    cache = {}

    def digits(x):
        if x not in cache:
            cache[x] = _bits(c, x, count)
        return cache[x]

    for x, y in pairs:
        for a, b in zip(digits(x), digits(y)):
            c.eq(a*b, a)


def _build(machine, proposition, trace, direct=0):
    codes = _validate(machine)
    _positive(proposition)
    if trace is None:
        c = Circuit()
        w = k_n = n_n = proof_n = None
    else:
        w, k_n = trace.width, trace.k
        n_n, proof_n = len(trace.steps), trace.initial[1]
        c = Circuit(encoding=True, size=16 * max(64, w) ** 2)
    proof = c.nat(proof_n)  # Exposed first for fast extraction.
    k, n = c.nat(k_n), c.nat(n_n)
    c.le(1, n)
    A = _direct_power(c, k, direct) if direct else power(c, 2, k, k_n)
    C = 8 * A
    c.lt(len(machine), C)
    c.lt(len(codes), C)
    L = (_direct_power(c, n*(k+3), direct) if direct else power(c, C, n, n_n))
    # Geometric sum of n lane indicators. The exact equality rules out any
    # ambiguity and avoids signed division gates in the top-level system.
    ones = c.nat(_pack([1] * n_n, k_n + 3) if c.encoding else None)
    c.eq((C - 1) * ones, L - 1)
    pairs = _rows(c, machine, codes, (proposition, proof), A, C, L, ones, trace)
    if direct:
        _direct_inclusions(c, pairs, direct)
    else:
        inclusions(c, pairs, w)
    return c


def _hybrid(machine, proposition, trace):
    """A small direct branch in parallel with the unrestricted branch.

    Column zero holds the common proof. Columns 1 and 2 enable one branch
    each, so the gated polynomials have degree at most three. Both branches
    also share the lane exponent and step count in columns 3 and 4. Inactive
    private coordinates may all be zero. This does not bound accepted runs.
    """
    _positive(proposition)
    count = 64 + 8 * proposition.bit_length()
    active = int(trace is not None and trace.width > count)
    branches = [_build(machine, proposition, None if active else trace, count),
                _build(machine, proposition, trace if active else None)]
    c = Circuit(encoding=trace is not None)
    if trace is not None:
        chosen = branches[active]
        c.nodes = chosen.nodes.copy()
        c.outputs.append(chosen.outputs[0])
    else:
        c.outputs.append(None)
    a = c.nat(1-active if c.encoding else None)
    b = c.nat(active if c.encoding else None)
    c.eq(a+b, 1)
    c.outputs.extend(chosen.outputs[1:3] if c.encoding else (None, None))
    for branch, part in enumerate(branches):
        offset = len(c.outputs)-3
        # Share the proof, lane exponent and step count. Allocate all
        # remaining variables in consecutive disjoint private intervals.
        def index(i):
            if i < 3:
                return (0, 3, 4)[i]
            return i+offset

        for row in part.rows:
            c.rows.append([[k, *sorted([1+branch, *map(index, indices)])]
                           for k, *indices in row])
        if branch == active:
            c.outputs.extend(part.outputs[3:])
        else:
            zero = c.lit(0).i if c.encoding else None
            c.outputs.extend([zero] * (len(part.outputs)-3))
    return c


def compile_machine(machine, proposition, *, fast=False):
    """Compile for all proof words, times and stack heights, including loops.

    fast=True adds a directly expandable short-run branch. Regardless of
    this parameter, the system accepts arbitrary finite accepting traces.
    """
    return (_hybrid if fast else _build)(machine, proposition, None)


def encode(machine, proposition, proof, max_steps=None, *, fast=False):
    """Produce a Circuit with the same equations and a compact assignment."""
    trace = run(machine, proposition, proof, max_steps)
    return (_hybrid if fast else _build)(machine, proposition, trace)


def witness_indices(*, fast=False):
    """Indices of the common input word and the exact acceptance time."""
    return (0, 4 if fast else 2)


def extract(solution):
    """Read the proof code of a promised dense or canonical compact solution.

    This operation deliberately skips checking the other fields. For untrusted
    input run the machine on this proof and compare a regenerated assignment.
    """
    if isinstance(solution, list):
        _positive(solution[0])
        return solution[0]
    tag, literal = solution["nodes"][solution["outputs"][0]]
    if tag != "lit":
        raise ValueError("Expected an exposed stack code")
    proof = int(literal, 16)
    _positive(proof)
    return proof


def equality_machine():
    """Accept equal input words of arbitrary length by consuming both stacks."""
    return {(0, E, E): (ACCEPT, KEEP, KEEP),
            (0, 0, 0): (0, POP, POP), (0, 1, 1): (0, POP, POP)}


if __name__ == "__main__":
    machine = equality_machine()
    compiled = compile_machine(machine, 5)
    witness = encode(machine, 5, 5)
    assert compiled.system() == witness.system()
    assert extract(witness.solution()) == 5
    try:
        encode(machine, 5, 6)
    except ValueError:
        pass
    else:
        raise AssertionError("a rejecting run encoded")
    from .circuit import expand, verify
    short = compile_machine(machine, 5, fast=True)
    solution = encode(machine, 5, 5, fast=True)
    assert short.system() == solution.system()
    full = expand(solution.solution())
    assert verify(short.system(), full)
    full[0] = 6
    assert not verify(short.system(), full)
    print("Matching systems, rejected 5 vs 6, expanded short assignment verified")
