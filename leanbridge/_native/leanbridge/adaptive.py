"""One fixed system for short, narrow and large two-stack runs.

The compiler emits all three alternatives. Each row is multiplied by its
own branch selector. Since selectors are natural and sum to one, exactly
one branch applies. A shared input and time are observable in every solution.
"""
from . import tracer as table, logtrace as log
from .circuit import Circuit
from .routing import Routing


def choose(machine, x, history):
    """Estimate both packed widths in one linear pass over operation keys."""
    t = len(history.keys)
    sizes = [x.bit_length(), history.proof.bit_length()]
    s = 1 + (max(t, *sizes)-1).bit_length()
    codes = table._validate(machine)
    d = 2*s + max(3, max(len(codes),len(machine)+1).bit_length()-2)
    peak = max(sizes)
    for key in history.keys:
        for i, op in enumerate(machine[key][1:]):
            sizes[i] += (op > 0) - (op == table.POP)
        peak = max(peak, *sizes)
    # Include a possible final push. This upper bound keeps the work on
    # any tableau selected by this rule within the packed log width.
    k = max(peak - 1, (max(len(codes),len(machine)) >> 3).bit_length())
    return "log" if (k+3)*t > Routing.capacity(s,d) else "tableau"


def _union(parts, selected):
    c = Circuit(encoding=selected is not None)
    if c.encoding:
        part = parts[selected]
        c.nodes = part.nodes
        c.outputs.append(part.outputs[0])
    else:
        c.outputs.append(None)
    def flag(i):
        return c.nat(int(selected == i) if c.encoding else None)
    f0, f1 = flag(0), flag(1)
    c.outputs.extend(parts[selected].outputs[1:3] if c.encoding else [None, None])
    f2 = flag(2)
    c.eq(f0+f1+f2, 1)
    zero = c.lit(0).i if c.encoding else None
    for i, part in enumerate(parts):
        selector = (1,2,5)[i]
        offset = len(c.outputs)-3
        def rename(j):
            return (0,3,4)[j] if j < 3 else j+offset
        for row in part.rows:
            c.rows.append([[k, *sorted([selector, *map(rename,ids)])] for k,*ids in row])
        c.outputs.extend(part.outputs[3:] if i==selected else [zero]*(len(part.outputs)-3))
    return c


def _build(machine, x, history):
    count = 64 + 8*x.bit_length()
    trace = selected = None
    if history is not None:
        if choose(machine, x, history) == "log":
            selected = 2
        else:
            trace = table.run(machine, x, history.proof, max_steps=len(history.keys))
            selected = int(trace.width > count)
    parts = (table._build(machine, x, trace if selected==0 else None, count),
             table._build(machine, x, trace if selected==1 else None),
             log._build(machine, x, history if selected==2 else None))
    return _union(parts, selected)


def compile_machine(machine, proposition):
    return _build(machine, proposition, None)


def encode(machine, proposition, proof, max_steps=None):
    return _build(machine, proposition, log._run(machine, proposition, proof, max_steps))

