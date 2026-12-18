"""Sparse polynomials on naturals with optional compact integer assignments.

Each row sums to zero. [coefficient, i, j] denotes coefficient*x[i]*x[j].
A signed wire is a difference of natural variables. The graph is just
a compression format for the solution, never part of the polynomial system.
"""
import operator
from math import prod


class _Ops:
    __slots__ = ()
    def __add__(self, x): return self.calc("+", self, x)
    def __sub__(self, x): return self.calc("-", self, x)
    def __rsub__(self, x): return self.calc("-", x, self)
    def __neg__(self): return self.calc("-", 0, self)
    def __mul__(self, x): return self.calc("*", self, x)
    def __floordiv__(self, x): return self.calc("//", self, x)
    def __rfloordiv__(self, x): return self.calc("//", x, self)
    def __mod__(self, x): return self.calc("%", self, x)
    def __rmod__(self, x): return self.calc("%", x, self)
    __rmul__ = __mul__
    __radd__ = __add__

    def __pow__(self, e):
        if type(e) is not int or e < 0:
            raise ValueError("expected a fixed nonnegative exponent")
        if not e:
            return self.one()
        y = self
        for b in bin(e)[3:]:
            y = y * y
            if b == '1':
                y = y * self
        return y

    def __bool__(self):
        raise TypeError("cannot branch on symbolic data")


class Val(_Ops):
    """A signed integer node. Floor and remainder require a positive divisor."""
    __slots__ = ("c", "i")
    def __init__(self, c, i):
        self.c, self.i = c, i

    def one(self):
        return self.c.lit(1)

    def calc(self, op, a, b):
        c = self.c
        return c._emit([op, c.val(a).i, c.val(b).i])

    def __abs__(self):
        return self.c._emit(["abs", self.i])


def _add(p, q, s=1):
    out = p.copy()
    for k, x in q.items():
        z = out.get(k, 0) + s*x
        if z:
            out[k] = z
        else:
            out.pop(k, None)
    return out


def _mul(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            k = tuple(sorted(i+j))
            out[k] = out.get(k, 0) + x*y
    return {k:x for k,x in out.items() if x}


class Expr(_Ops):
    __slots__ = ("c", "p", "v", "nonnegative")
    def __init__(self, c, poly, v, nonnegative):
        self.c, self.p, self.v, self.nonnegative = c, poly, v, nonnegative

    def one(self):
        return self.c.expr(1)

    def __abs__(self):
        y = self.c.nat(abs(self.v) if self.c.encoding else None)
        self.c.eq(y*y, self*self)
        return y

    def calc(self, op, a, b):
        c = self.c
        a, b = c.expr(a), c.expr(b)
        if op in ("//", "%"):
            c.le(1, b)
            q = c.signed(a.v // b.v if c.encoding else None)
            r = c.nat(a.v % b.v if c.encoding else None)
            c.eq(a, q*b + r)
            c.lt(r, b)
            return q if op == "//" else r
        nn = a.nonnegative and b.nonnegative and op != "-"
        if op == "*":
            if any(len(k)==2 for k in a.p):
                same = a is b
                a = c._wire(a)
                if same:
                    b = a
            if any(len(k)==2 for k in b.p):
                b = c._wire(b)
            p = _mul(a.p, b.p)
        else:
            p = _add(a.p, b.p, 1 if op=="+" else -1)
        v = a.v.calc(op, a.v, b.v) if c.encoding else None
        out = Expr(c, p, v, nn)
        return c._wire(out) if len(p) > 8 else out


class Circuit:
    def __init__(self, encoding=False, size=None):
        self.encoding = encoding
        self.size = max(64, size or 64) if encoding else None
        self.rows, self.nodes, self.outputs = [], [], []
        self._constants, self._evaluated = {}, {}

    def _emit(self, node):
        self.nodes.append(node)
        return Val(self, len(self.nodes)-1)

    def lit(self, n):
        if not self.encoding:
            return None
        if type(n) is not int:
            raise TypeError("expected integer literal")
        if n not in self._constants:
            self._constants[n] = self._emit(["lit", hex(n)])
        return self._constants[n]

    def val(self, x):
        if not self.encoding:
            return None
        if isinstance(x, (Expr, Val)):
            if x.c is not self:
                raise ValueError("foreign node")
            return x.v if isinstance(x, Expr) else x
        return self.lit(x)

    def small(self, x):
        if not self.encoding:
            raise ValueError("no witness")
        i = self.val(x).i
        _evaluate(self.nodes, [i], self._evaluated, max(1<<20, 128*self.size))
        return self._evaluated[i]

    def expr(self, x):
        if isinstance(x, Expr) and x.c is self:
            return x
        if type(x) is not int:
            raise TypeError("expected polynomial expression or integer")
        return Expr(self, {():x} if x else {}, self.lit(x), x>=0)

    def nat(self, value=None):
        v = self.val(value)
        i = len(self.outputs)
        self.outputs.append(v.i if self.encoding else None)
        return Expr(self, {(i,):1}, v, True)

    def signed(self, value=None):
        v = self.val(value)
        pos = (abs(v)+v)//2 if self.encoding else None
        p = self.nat(pos)
        n = self.nat(pos-v if self.encoding else None)
        return Expr(self, _add(p.p, n.p, -1), v, False)

    def _wire(self, x):
        w = (self.nat if x.nonnegative else self.signed)(x.v)
        self.eq(w, x)
        return w

    def eq(self, a, b):
        p = _add(self.expr(a).p, self.expr(b).p, -1)
        if p:
            self.rows.append([[n, *m] for m, n in sorted(p.items())])

    def le(self, a, b):
        d = self.expr(b)-a
        self.eq(d, self.nat(d.v))

    def lt(self, a, b):
        self.le(self.expr(a)+1, b)

    def cong(self, a, b, mod):
        self.le(1, mod)
        diff = self.expr(a)-b
        q = self.signed(diff.v // self.val(mod) if self.encoding else None)
        self.eq(diff, q*mod)

    def system(self):
        return {"variables":len(self.outputs), "rows":self.rows}

    def solution(self):
        if not self.encoding:
            raise ValueError("compile mode has no assignment")
        return {"nodes":self.nodes, "outputs":self.outputs}


_OPS = {"+":operator.add, "-":operator.sub, "*":operator.mul,
        "//":operator.floordiv, "%":operator.mod, "abs":abs}


def _evaluate(nodes, targets, values, max_bits):
    for target in targets:
        stack = [target]
        while stack:
            i = stack[-1]
            if type(i) is not int or not 0 <= i < len(nodes):
                raise ValueError("node index out of range")
            if i in values:
                stack.pop()
                continue
            op, *args = nodes[i]
            if op == "lit":
                s, = args
                value = int(s, 16)
            else:
                if op not in _OPS or len(args) != (1 if op == "abs" else 2):
                    raise ValueError("invalid operation")
                if any(type(j) is not int or not 0 <= j < i for j in args):
                    raise ValueError("noncausal wire")
                missing = [j for j in args if j not in values]
                if missing:
                    stack.extend(missing)
                    continue
                vs = [values[j] for j in args]
                if op in ("//", "%") and vs[1] <= 0:
                    raise ValueError("nonpositive divisor")
                value = _OPS[op](*vs)
            if max_bits is not None and value.bit_length() > max_bits:
                raise OverflowError(f"node {i} exceeds {max_bits} bits")
            values[i] = value
            stack.pop()


def expand(solution, max_bits=1000000):
    """Expand an assignment. max_bits=None disables the per-node limit."""
    if isinstance(solution, list):
        return solution
    vals = {}
    _evaluate(solution["nodes"], solution["outputs"], vals, max_bits)
    return [vals[i] for i in solution["outputs"]]


def verify(system, solution, max_bits=1000000):
    """Check all rows over naturals. Exceeding max_bits raises OverflowError."""
    try:
        xs = expand(solution, max_bits)
        if len(xs) != system["variables"] or any(type(x) is not int or x < 0 for x in xs):
            return False
        return all(sum(term[0]*prod(xs[i] for i in term[1:]) for term in row)==0
                   for row in system["rows"])
    except (ValueError, KeyError, IndexError, ZeroDivisionError, TypeError):
        return False

