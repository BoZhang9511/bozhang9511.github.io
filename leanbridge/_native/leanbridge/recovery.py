"""Optional unbounded search when a checked existential proof hides its data.

Only invoked after native proof checking. Termination assumes Nat-existential
soundness for the trusted Lean environment. No efficiency guarantee.
"""
from itertools import count
import operator

from . import diophantine as dio
from .logtrace import _run as run
from .acceptance import _instance, _encode_run


def _vectors(n):
    if n == 0:
        yield []
        return
    def fixed(total, length):
        if length == 1:
            yield [total]
            return
        for head in range(total+1):
            for tail in fixed(total-head, length-1):
                yield [head, *tail]

    for total in count():
        yield from fixed(total, n)


_OPERATORS = {"eq":operator.eq, "le":operator.le, "lt":operator.lt,
              "add":operator.add, "mul":operator.mul}


def _eval(t, xs):
    op, a, *rest = t
    if op == "lit":
        return a
    if op == "var":
        return xs[a]
    b, = rest
    x = _eval(a, xs)
    if op == "and":
        return x and _eval(b, xs)
    if op == "or":
        return x or _eval(b, xs)
    if op == "pow":
        return x**b
    return _OPERATORS[op](x, _eval(b, xs))


def recover(a):
    if a["mode"] != "machine":
        spec = a["spec"]
        for xs in _vectors(spec["arity"]):
            if _eval(spec["body"], xs):
                sol = dio.from_witnesses(spec, xs)
                if not dio.verify(a["system"], sol):
                    raise ValueError("system changed")
                return sol
        raise ValueError("closed arithmetic formula was false")
    machine, x, fast = _instance(a)
    # Dovetail input and time using doubling to limit repeated work.
    bound = 1
    while True:
        for y in range(1, bound+1):
            try:
                run(machine, x, y, max_steps=bound)
            except (ValueError, TimeoutError):
                continue
            c = _encode_run(a, machine, x, y, bound, fast)
            if c.system() != a["system"]:
                raise ValueError("system changed")
            return c.solution()
        bound *= 2

