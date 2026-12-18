"""Direct compilation of the existential polynomial fragment over Nat."""
from .circuit import Circuit, expand, verify


def build(spec, witnesses=None):
    """Return a system, or the same system with an assignment.

    The first coordinates are exactly the existential witnesses in order.
    Each inequality gets a slack, even inside unused disjunctions.
    """
    n = spec["arity"]
    if witnesses is not None:
        if len(witnesses) != n or any(type(x) is not int or x < 0 for x in witnesses):
            raise ValueError("expected one natural number per existential")
    c = Circuit(encoding=witnesses is not None)
    xs = [c.nat(witnesses[i] if c.encoding else None) for i in range(n)]

    def arith(t):
        op, a, *rest = t
        if op == "lit":
            return c.expr(a)
        if op == "var":
            return xs[a]
        b, = rest
        left = arith(a)
        if op == "pow":
            # Force a wire to avoid expanding large constant powers.
            return (c._wire(left) if b > 2 and not any(left.p) else left)**b
        if op == "mul":
            return left*arith(b)
        if op == "add":
            return left+arith(b)
        raise ValueError(f"unsupported arithmetic {op}")

    def residual(t):
        op, a, b = t
        if op == "and":
            return residual(a)**2 + residual(b)**2
        if op == "or":
            return residual(a)*residual(b)
        d = arith(b) - arith(a)
        if op == "eq":
            return d
        if op in ("lt", "le"):
            if op == "lt":
                d = d - 1
            v = c.val(d)
            return d - c.nat((abs(v)+v)//2 if c.encoding else None)
        raise ValueError(f"unsupported relation {op}")

    def require(t):
        if t[0] == "and":
            require(t[1])
            require(t[2])
        else:
            c.eq(residual(t), 0)

    require(spec["body"])
    return c


def from_witnesses(spec, witnesses):
    """Fill auxiliary coordinates, then independently check every equation."""
    c = build(spec, witnesses)
    assignment = expand(c.solution(), max_bits=None)
    if not verify(c.system(), assignment):
        raise ValueError("the supplied numbers do not satisfy the goal")
    return assignment


def proof_term(witnesses):
    """Produce a fresh Lean term checking a closed decidable arithmetic fact."""
    if not witnesses:
        return "by decide"
    return "⟨" + ", ".join([*(hex(n) for n in witnesses), "by decide"]) + "⟩"

