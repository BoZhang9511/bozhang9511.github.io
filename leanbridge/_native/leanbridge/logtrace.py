"""Unbounded two-stack acceptance via sorted, packed memory logs.

The interface follows tracer.compile_machine and tracer.encode with fast=False.
The first three variables hold the second input y, log2(lanes) and the exact
acceptance time. For a fixed machine the compact arithmetic graph has size
quasi-linear in the number of steps plus total input bits. This is a graph
size bound. Materializing the values and numeric verification cost far more.

Each stack uses H initialization records followed by H transition or idle
records, with N=2H the next sufficient power of two. Its pointer starts at H,
moves left on push, and moves right on pop. Every real record accesses the
pre-transition top. A push writes its new bit at the *next* record. Remaining
accesses are reads. Sorting by (address, time) makes it possible to check each
read against its immediate predecessor using a single packed shift.

The simple tableau in tracer.py has smaller constants on short examples.
Neither backend translates the native Lean verifier into a machine.
"""
from dataclasses import dataclass

from .circuit import Circuit
from .inclusion import inclusions
from .power import power
from .routing import Routing
from .tracer import ACCEPT, E, POP, PUSH0, PUSH1, _pack, _positive, _validate


def _bits(x):
    """Initial data in top-to-bottom order (omit the sentinel)."""
    return [int(b) for b in bin(x)[3:][::-1]]


def _top_code(top):
    return 2 if top == E else top


@dataclass
class _Run:
    proof: int
    keys: list
    final: tuple


def _run(machine, proposition, proof, max_steps):
    """Stream the simulation using mutable stacks, without retaining snapshots."""
    _positive(proposition)
    _positive(proof)
    _validate(machine)
    stacks = [list(reversed(_bits(x))) for x in (proposition, proof)]

    def tops():
        return tuple(st[-1] if st else E for st in stacks)

    q, keys = 0, []
    while q != ACCEPT:
        if max_steps is not None and len(keys) >= max_steps:
            raise TimeoutError("Host simulation step limit reached")
        key = q, *tops()
        if key not in machine:
            raise ValueError("No transition for " + repr(key))
        keys.append(key)
        q, *ops = machine[key]
        for st, op in zip(stacks, ops):
            if op == POP:
                st.pop()
            elif op in (PUSH0, PUSH1):
                st.append(op-PUSH0)
    return _Run(proof, keys, tops())


def _records(machine, initial, side, run, half):
    """Chronological memory records. No stack state is copied along the way."""
    bits = _bits(initial)
    records = [(half+i, 1, bit) for i, bit in enumerate(bits)]
    records.append((half+len(bits), 1, 2))
    for i in range(len(bits)+1, half):
        records.append((half+i, 1, 0))
    addr, write = half, 0
    for key in run.keys:
        records.append((addr, write, _top_code(key[side])))
        op = machine[key][side]
        write = int(op in (PUSH0, PUSH1))
        addr += int(op == POP) - write
    last = addr
    for _ in range(half-len(run.keys)):
        records.append((addr, write, _top_code(run.final[side-1])))
        write = 0
    return records, last


def _column(c, bits, gen):
    return c.nat(_pack(list(gen()), bits) if c.encoding else None)


def _sorted(c, router, pairs, word, records, bits):
    """Sort a packed record column and check its memory discipline."""
    C, N, I, L = router.C, router.N, router.ones, router.limit
    order = destination = None
    if c.encoding:
        order = sorted(range(len(records)), key=lambda i: records[i][0])
        destination = [0] * len(order)
        for j, i in enumerate(order):
            destination[i] = j

    def field(k):
        return _column(c, bits, lambda: (records[i][k] for i in order))

    address, written, symbol = (field(k) for k in range(3))
    time = _column(c, bits, lambda: order)
    pairs.extend(((address, (N-1)*I), (written, I), (symbol, 3*I), (time, (N-1)*I)))
    key = address*N + time
    router.permute(word, key*8 + written*4 + symbol, destination)

    # All fields are bounded so the lane inequalities below cannot borrow.
    # For example key = prev(key) + (I-1) + delta, delta < N^2 per lane,
    # gives RHS digits below 2*N^2 < C. This enforces strict key order.
    prev_key = (C*key) % L
    prev_addr = (C*address) % L
    prev_symbol = (C*symbol) % L
    pairs.append((key - prev_key - (I-1), (N*N-1)*I))
    pairs.append((address - prev_addr, (N-1)*written))
    c.eq(written % C, 1)

    # A read must be at the preceding address with the same symbol.
    read = _column(c, bits, lambda: (0 if records[i][1] else records[i][2]
                                    for i in order))
    pairs.extend(((read, 3*(I-written)),
                  (symbol-read, 3*written),
                  (prev_symbol-read, 3*written)))


def _stack(c, router, pairs, machine, flags, idle, side, initial,
           H, B, ilo, ihi, times, init_times, run, half, bits):
    C, I, L, N = router.C, router.ones, router.limit, router.N
    records = last = length = None
    if c.encoding:
        value = c.small(initial)
        length = value.bit_length()-1
        records, last = _records(machine, value, side, run, half)

    # The leading one selects the empty-stack cell, represented by symbol 2.
    n = c.nat(length)
    c.lt(n, H)
    sentinel = power(c, 2, n, length)
    c.le(sentinel, initial)
    c.lt(initial, sentinel*2)
    data = router.dilate(initial) + power(c, C, n, length)

    def select(op):
        return sum((flag for k, flag in flags.items() if machine[k][side] == op),
                   c.expr(0))

    pop = select(POP)
    push1 = select(PUSH1)
    push = select(PUSH0) + push1
    addr = _column(c, bits, lambda: [0]*half + [r[0] for r in records[half:]])
    pairs.append((addr, (N-1)*ihi))
    end = c.nat(last)
    c.lt(end, N)
    # For every step, addr[i] + pop[i] = addr[i+1] + push[i].
    c.eq(C*(addr+pop) + B*H, addr + C*push + L*end)
    address = H*ilo + init_times + addr

    # The final push need not be stored if there is no next record.
    overwrites = (C*push) % L
    ones_written = (C*push1) % L
    written = ilo + overwrites
    padding = _column(c, bits, lambda:
                      [0]*(half+len(run.keys)) +
                      [r[2] for r in records[half+len(run.keys):]])
    pairs.append((padding, 3*idle))
    symbol = data + padding + sum(_top_code(k[side])*f for k, f in flags.items())
    pairs.append((symbol-ones_written, 3*(I-overwrites)))
    _sorted(c, router, pairs, (address*N+times)*8 + written*4 + symbol, records, bits)


def _build(machine, proposition, run):
    _positive(proposition)
    codes = _validate(machine)
    # N>=2, C>=8*N^2. Ensure C also exceeds all finite table sizes.
    extra = max(3, max(len(codes), len(machine)+1).bit_length()-2)
    y_n = s_n = steps_n = half = bits = width = None
    if run is not None:
        y_n, steps_n = run.proof, len(run.keys)
        need = max(proposition.bit_length(), y_n.bit_length(), steps_n)
        s_n = 1 + (need-1).bit_length()
        half, bits = 1 << (s_n-1), 2*s_n + extra
        width = Routing.capacity(s_n, bits)
    c = Circuit(encoding=run is not None,
                size=16*max(64, width)**2 if run is not None else None)
    proof, s, t = c.nat(y_n), c.nat(s_n), c.nat(steps_n)
    c.le(1, s)
    pairs = []
    router = Routing(c, pairs, s, 2*s + extra)
    C, I, L, N = router.C, router.ones, router.limit, router.N
    H = c.nat(half)
    c.eq(2*H, N)
    B = power(c, C, H, half)
    ilo = _column(c, bits, lambda: [1]*half)
    c.eq((C-1)*ilo, B-1)
    ihi = I-ilo
    times = _column(c, bits, lambda: range(2*half))
    init_times = _column(c, bits, lambda: range(half))
    c.eq((C-1)*times, (N-1)*L - (I-1))
    c.eq((C-1)*init_times, (H-1)*B - (ilo-1))

    # Exactly one transition or terminal idle per lane of the high half.
    flags = {}
    source = target = 0
    for key in sorted(machine):
        flag = _column(c, bits, lambda: [0]*half + [int(k == key) for k in run.keys])
        flags[key] = flag
        pairs.append((flag, ihi))
        source += codes[key[0]] * flag
        target += codes[machine[key][0]] * flag
    idle = _column(c, bits, lambda: [0]*(half+steps_n) + [1]*(half-steps_n))
    pairs.append((idle, ihi))
    active = sum(flags.values(), c.expr(0))
    c.eq(active + idle, ihi)
    source += codes[ACCEPT]*idle
    target += codes[ACCEPT]*idle
    c.eq(C*target + B*codes[0], source + L*codes[ACCEPT])
    # Only the accepting state can idle. There are at most H < C-1
    # transitions, so the digit sum recovers the first acceptance time.
    c.eq(active % (C-1), t)
    c.le(1, t)
    c.le(t, H)
    for side, initial in enumerate((proposition, proof), 1):
        _stack(c, router, pairs, machine, flags, idle, side, initial,
               H, B, ilo, ihi, times, init_times, run, half, bits)

    # One shared inclusion system covers both memories and all routing stages.
    inclusions(c, pairs, width)
    return c


def compile_machine(machine, proposition):
    """Emit one finite equation system independent of time and proof size."""
    return _build(machine, proposition, None)


def encode(machine, proposition, proof, max_steps=None):
    """Emit the same system and a compact arithmetic assignment for this run.

    The optional limit is a simulation guard only, never a compiler input.
    The second input and exact acceptance time are exposed as literal nodes
    at output indices 0 and 2, matching tracer.witness_indices(fast=False).
    """
    return _build(machine, proposition, _run(machine, proposition, proof, max_steps))
