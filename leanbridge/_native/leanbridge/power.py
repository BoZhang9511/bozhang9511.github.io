"""Exact unbounded powers for positive bases, with compact DAG witnesses.

Equations follow §§5–6 of lean4-polynomials.tex. The height certificate is
shared by all power calls in a Circuit. Its *witness* uses a refinement of
compact.tex §§S4–S5 with O(log(size)) floors, keeping the Bézout coefficients
small. Neither the scalar nor a time or height bound occurs in the equations.
"""


def _raw(a, b, c, d):
    """Unreduced pairs for x(2iG) and x((2i+1)G) on y²+y=x³−x."""
    ab, a2, b2 = a*b, a*a, b*b
    ad, bc = a*d, b*c
    F = a2*a2 + 2*ab*(ab-b2) + b2*b2
    D = 4*ab*(a2-b2) + b2*b2
    H = 2*(ad+bc)*(a*c-b*d) + b2*d*d
    J = (ad-bc)**2
    return F, D, H, J


def _residue_cycle():
    """The first step mod 37 enters an 18-cycle with F and J units."""
    point = (1, 1, -1, 1)
    inverses = []
    for i in range(19):
        point = tuple(v % 37 for v in _raw(*point))
        if i == 0:
            start = point
        inverses.append((pow(point[0], -1, 37), pow(point[3], -1, 37)))
    if point != start:
        raise ArithmeticError("Incorrect elliptic residue cycle")
    return tuple(inverses[:-1])


_INVERSES = _residue_cycle()


def _double(state, inverses):
    """Update two reduced fractions and ua+vb=rc+sd=1.

    The curve identity gives Bézout certificates with right side 37 or
    37². The residue cycle gives inverses of 37 modulo F and J directly.
    Thus no division by a gcd is needed and raw coordinates stay reduced.
    """
    a, b, c, d, u, v, r, s = state
    F, D, H, J = _raw(a, b, c, d)
    inv_f, inv_j = inverses
    # For Z=F or J, (1-Z*(Z^-1 mod 37))/37 inverts 37 mod Z.
    wf, wj = (1-F*inv_f)//37, (1-J*inv_j)//37

    # Write f(x)=(x²+1)²-2x and g(x)=4x³-4x+1. From
    # (64-48x²)f(x)+(12x³+20x-27)g(x)=37 at x=a/b
    # we obtain B*D = 37*b^7 mod F. The expression before reducing I
    # satisfies b*I=1-u^4*F. Expand (F-a^4)/b to save a division.
    ua = u*a
    I = (v*(1+ua)*(1+ua*ua) - u**4*b*(2*a*a-2*a*b+b*b)) % F
    B = 12*a**3 + 20*a*b*b - 27*b**3
    V = (B*(I**7)*wf) % F
    U = (1-V*D)//F

    # Group 1=(urac)^2+(1-urac)*(1+urac) into h*b+k*d using
    # (ac+bd)^2=bd(ad+bc). Then Ib and Id invert b and d mod ad-bc.
    z = u*r
    t = z*a*c
    h = z*z*d*(a*d+b*c-2*a*c-b*d) + v*(1-s*d)*(1+t)
    k = s*(1+t)
    Ib = (h+k*(u*c+v*d)) % J
    Id = (k+h*(r*a+s*b)) % J
    # At X=a/b=c/d mod ad-bc, f(X)=0 and H*(Ib*Id)^2=g(X).
    # Hence A*H=1 mod ad-bc. One Newton step squares the modulus.
    X = a*Ib
    A = ((12*X**3+20*X-27)*(Ib*Id)**2*wj) % J
    R = (A*(2-A*H)) % J
    S = (1-R*H)//J
    return F, D, H, J, U, V, R, S


def _certificate(literal, bits):
    """Build a witness at j=2^bits. Pass int for a numerical test."""
    if bits < 11:
        raise ValueError("Height construction requires floor(j/10) >= 128")
    state = tuple(map(literal, (1, 1, -1, 1, 1, 0, 0, 1)))
    for i in range(bits-1):
        state = _double(state, _INVERSES[i % len(_INVERSES)])
    return literal(2)**((1 << bits)//10), *state


def _height_guard(c, bits=None):
    """Constrain V and W so that log2(W)<V-2 for *all* assignments."""
    if hasattr(c, "_guard"):
        return c._guard
    if c.encoding:
        # The template takes size >= 64 including U and all trace widths.
        # Even with e <= size^6 and bitlength(g) <= size^8 the required
        # L = max(128, 2e+2, 2*(isqrt(e*bitlength(A0))+1)) is covered.
        # An explicit smaller choice is useful for isolated gadget tests.
        if bits is None:
            bits = 12*c.size.bit_length()+16
        values = _certificate(c.lit, bits)
    else:
        values = (None,)*9
    V = c.nat(values[0])
    c.le(1 << 128, V)

    def reduced_height(p, q, u, v):
        a, b = c.signed(p), c.nat(q)
        c.le(1, b)
        c.eq(c.signed(u)*a + c.signed(v)*b, 1)
        witness = None
        if c.encoding:
            n = abs(p)
            witness = (n+q+abs(n-q))//2
        height = c.nat(witness)
        c.le(a, height)
        c.le(-a, height)
        c.le(b, height)
        c.eq((height*height-a*a)*(height-b), 0)
        return a, b, height

    _, a0, b0, d0, f0, u0, v0, r0, s0 = values
    a, b, W = reduced_height(a0, b0, u0, v0)
    d, f, H = reduced_height(d0, f0, r0, s0)
    c.le(1, a*a)
    # With x=a/b and z=d/f the equation is (xz+1)^2=x+z.
    # Set y=-x-x²z to recover y²+y=x³-x and z=(y/x)²-x.
    c.eq((a*d+b*f)**2, b*f*(a*f+b*d))
    c.le(V*W, H)
    c.le(H, V*V*W)
    c._guard = V, W
    return c._guard


def _pell(base, exp):
    """Return U_exp, U_(exp+1) by doubling in the witness DAG."""
    if exp == 0:
        return 0, 1
    s, t = 1, base
    for bit in bin(exp)[3:]:
        s, t = s*(2*t-base*s), t*t-s*s
        if bit == "1":
            s, t = t, base*t-s
    return s, t


def power(c, g, e, exp):
    """Constrain y=g^e on naturals with g>=1 and return y.

    exp supplies the witness exponent only. The equations use e, even
    when the witness exponent is zero. No upper bound is imposed on e.
    """
    if c.encoding and (not isinstance(exp, int) or exp < 0):
        raise ValueError("A nonnegative integer witness exponent is required")
    c.le(1, g)
    c.le(0, e)
    y = c.nat(c.val(g)**exp if c.encoding else None)
    V, W = _height_guard(c)

    def pair(base):
        p, q = _pell(c.val(base), exp) if c.encoding else (None, None)
        s, t = c.nat(p), c.nat(q)
        c.lt(s, t)
        c.eq(s*s+t*t, 1+base*s*t)
        c.cong(s, e, base-2)
        return s, t

    # The first pair ensures the final modulus exceeds both y and g^e.
    # This works for g=1 as well, when the modulus is A-2.
    _, t0 = pair(g+e+5)
    A = t0 + g*g + y + e + V + 10
    s, t = pair(A)
    c.le(t, W)
    c.cong(y, t+(g-A)*s, A*g-g*g-1)
    return y
