"""Unbounded simultaneous bitwise inclusion over N.

Sections 6–10 of lean4-polynomials.tex (r=1) and S2–S3 of compact.tex.
Lower-case *_n parameters describe the encoder's choices only. In compile
mode they are None. No loop over the width or the prime rows emits equations.
"""
from math import isqrt

from .power import power


_MIN_U = 64


def _prime_rows(width):
    """Choose even U >= 64 and width distinct primes strictly in (U, 2U)."""
    if width < 1:
        raise ValueError("inclusion width must be positive")
    bits = (width * width.bit_length()).bit_length()
    u = max(_MIN_U, 2 * width, 2 * ((width * (7 * bits + 10) + 19) // 20))
    while True:
        sieve = bytearray(b'\x01') * (2 * u)
        for i in range(2, isqrt(2 * u - 1) + 1):
            if sieve[i]:
                sieve[i*i::i] = bytes((2 * u - 1 - i*i) // i + 1)
        primes = []
        for p in range(u + 1, 2 * u, 2):
            if sieve[p]:
                primes.append(p)
                if len(primes) == width:
                    return u, primes
        u *= 2


def _basis(c, u, primes):
    """Return nodes for M, CRT basis mod M^(2k), and sum e_p (M/p)^k.

    For m_p=M/p, the weight m_p^(2k) vanishes at every other row.
    Divide all weights by their sum S via a *single* Newton lift. The
    initial inverse is sum m_p^d with d>0 and d=-2k mod (p-1), by
    Fermat. Each step squares 1-S*inv, so the final inverse works mod Q.
    """
    k = 2 * u
    prefix = [c.lit(1)]
    for p in primes:
        prefix.append(prefix[-1] * p)
    suffix = c.lit(1)
    weights = []
    total = inv = weighted_sum = c.lit(0)
    for i in reversed(range(len(primes))):
        p = primes[i]
        m = prefix[i] * suffix
        suffix = suffix * p
        power_k = m ** k
        weight = power_k * power_k
        weights.append(weight)
        total = total + weight
        inv = inv + m ** (p - 1 - (2*k) % (p - 1))
        weighted_sum = weighted_sum + weight * power_k
    for _ in range((2*k - 1).bit_length()):
        inv = inv * (2 - total * inv)
    inv = inv % (prefix[-1] ** (2*k))
    basis = [inv * weight for weight in reversed(weights)]
    return prefix[-1], basis, inv * weighted_sum


def _positive_crt(c, basis, digits, modulus):
    x = c.lit(0)
    for e, d in zip(basis, digits, strict=True):
        if d:
            x = x + (e if d == 1 else e * d)
    return 1 + ((x - 1) % modulus)


def _word_crt(c, basis, word, modulus):
    # Reading bytewise avoids quadratic time from successively shifting a
    # long Python integer. Only set bits contribute to the CRT sum.
    x = c.small(word)
    if x < 0 or x.bit_length() > len(basis):
        raise ValueError("word outside the chosen inclusion width")
    total = c.lit(0)
    for j, byte in enumerate(x.to_bytes((x.bit_length() + 7) // 8, "little")):
        while byte:
            mask = byte & -byte
            total = total + basis[8 * j + mask.bit_length() - 1]
            byte ^= mask
    return total % modulus


def _legendre(c, a, b, n):
    """K_i = i! b^i kappa_i, returned at indices n and n−1."""
    x, y = c.val(a), c.val(b)
    linear, square = 2 * x + y, y * y
    prev, curr = c.lit(0), 2 * y
    for i in range(1, n):
        prev, curr = curr, (2*i + 1)*linear*curr - (i*i)*square*prev
    return curr, n * prev


def _pade(c, a, b, nu, nu_n, F, D, *, unit=False):
    """Return numerator and denominator for the exact Padé ratio."""
    c.lt(F**4 * b, a)
    if not unit:
        # The caller constructs b by POW(2, exponent), and a as 2*h + 1.
        c.lt(F, b)
    coeff_base = (1 + a) * (1 + a + b)

    def coefficient(i, i_n):
        radix = power(c, coeff_base, i, i_n) + 1
        place = power(c, radix, i, i_n)
        expanded = power(c, (radix + a)*(radix + a + b), i, i_n)
        return (expanded // place) % radix

    p = coefficient(nu, nu_n)
    prev = coefficient(nu - 1, nu_n - 1 if c.encoding else None)
    rhs = 1 if unit else power(c, b, 2*nu - 1, 2*nu_n - 1 if c.encoding else None)
    q_n, qp_n = _legendre(c, a, b, nu_n) if c.encoding else (None, None)
    q, qp = c.nat(q_n), c.nat(qp_n)
    c.eq(nu * (prev*q - p*qp), 2 * D * rhs)
    den = D * p
    c.le(a * q, b * den)
    return q, den


def _truncation(c, t, base, b, d, fact, tail_den):
    """Emit the truncated sum and the half-index of the nearest odd a.

    S3 sums through 2d+10. Stopping at d+1 already leaves a tail below
    2(t/B)^(d+2) <= 2 B^(-d-1)/(2 nu)^(16(d+2)) by the constraint on
    B. This uses less than 1/8 of the permitted error. The remaining
    errors are bounded by B^(-d-3/2), t B^(-2d-3), and B^(-d-3).
    """
    t, base, b = c.val(t), c.val(base), c.val(b)
    falling = z = c.lit(1)
    for j in range(1, d + 2):
        falling = (t - (j - 1)) * falling
        z = (j * base) * z + falling
        if j == d:
            w = z // fact
    # u = (z - tail_den) / tail_den > 0, a = 2*floor(b/(2*u)) + 1.
    return w, (b * tail_den) // (2 * (z - tail_den))


class _Digits:
    """Share all t-independent constraints for a given d and common base."""

    def __init__(self, c, base, d, d_n, height):
        self.c, self.base = c, base
        self.d, self.d_n = d, d_n
        self.nu = nu = d + 1
        self.nu_n = nu_n = d_n + 1 if c.encoding else None
        c.le(1, d)
        self.F = F = power(c, 2*nu, nu, nu_n)
        self.base_d = power(c, base, d, d_n)
        lower = self.base_d * base**3
        exponent_n = 1 + height * (d_n + 3) if c.encoding else None
        self.b = b = power(c, 2, c.nat(exponent_n), exponent_n)
        c.le(lower, b)
        c.lt(b, 2*lower)
        factorial = None
        if c.encoding:
            # d!, nu! are witness choices. A shared scalar D=nu!
            # satisfies every Padé equation for this d.
            f = c.lit(1)
            for j in range(2, d_n + 1):
                f = f * j
            self.fact = f
            factorial = f * nu_n
            self.tail_den = factorial * c.val(self.base_d) * c.val(base)
        self.D = D = c.nat(factorial)
        c.le(1, D)
        c.le(D, F)
        self.first = _pade(c, base, 1, nu, nu_n, F, D, unit=True)

    def read(self, t, rows=None):
        """Force W=sum_{j<=d} binom(t,j) B^(d−j).

        For CRT inputs, requiring the low digit divisible by Q ensures
        0 <= t_p < d in every row. W mod Q then holds 2^t_p rowwise.
        """
        c, base, d, d_n = self.c, self.base, self.d, self.d_n
        c.le(1, t)
        if rows is not None:
            c.le(t, rows)
        minimum = power(c, ((2*self.nu)**16)*t, d + 2,
                        d_n + 2 if c.encoding else None)
        c.le(minimum, base)
        w_n = half_n = None
        if c.encoding:
            w_n, half_n = _truncation(c, t, base, self.b, d_n,
                                      self.fact, self.tail_den)
        w = c.nat(w_n)
        a, b = 2*c.nat(half_n) + 1, self.b
        c.le(b*b*base, a*a)
        q1, r1 = self.first
        q2, r2 = _pade(c, a, b, self.nu, self.nu_n, self.F, self.D)
        c.le(abs(q2*r1 - t*q1*r2) * self.base_d * base, r1*r2)
        c.lt(2 * abs(self.base_d*(a+b) - w*a), a)
        digit = w % base
        if rows is not None:
            c.cong(digit, 0, rows)
        return w, digit


def inclusions(c, pairs, width):
    """Constrain x & y == x for each pair (x,y), using one shared CRT.

    With encoding disabled, width must be None. The system size depends
    only on the number of pairs, and the width is an existential variable.
    """
    if not pairs:
        return
    u_n = k_n = m_n = height = None
    if c.encoding:
        u_n, primes = _prime_rows(width)
        c.size = max(c.size, u_n)
        k_n = 2 * u_n
        m_n, basis, inverse = _basis(c, u_n, primes)
        # A sharper version of H=100 U^3 from S3. Here Q < 2^q_bits
        # and every upper argument t < 2^t_bits. The additional factor
        # U+2 also makes (1+(Q+1)/2^H)^(U+3) strictly less than 2.
        q_bits = 2 * k_n * sum(p.bit_length() for p in primes)
        t_bits = max(q_bits, (u_n + 3) * u_n.bit_length())
        height = (u_n + 2) * (t_bits + 16 * (2*u_n+2).bit_length())
    w = c.nat(width)
    half = c.nat(u_n // 2 if c.encoding else None)
    u = 2 * half
    k = 2 * u
    m = c.nat(m_n)
    c.le(1, w)
    c.le(w, half)
    c.le(_MIN_U, u)
    c.lt(1, m)
    mk = power(c, m, k, k_n)
    Q = mk * mk

    base_n = None
    if c.encoding:
        mod = c.val(Q)
        base_n = mod * ((c.lit(2)**height) // mod + 1) + 1
    base = c.nat(base_n)
    c.le(2, base)
    c.cong(base, 1, Q)
    full = _Digits(c, base, u, u_n, height)
    short = _Digits(c, base, half, u_n // 2 if c.encoding else None, height)

    # Enforce gcd(M, U!) = 1 using an inverse. In the witness use Fermat
    # powers rowwise, avoiding expanded factorial arithmetic and xgcd.
    high = power(c, u, u + 3, u_n + 3 if c.encoding else None)
    _, binom = full.read(high)
    fact = power(c, high, u, u_n) // binom
    bezout_n = offsets_n = labels_n = None
    if c.encoding:
        bezout_n = c.lit(0)
        for p, e in zip(primes, basis, strict=True):
            bezout_n = bezout_n + e * (full.fact ** (p - 2))
        bezout_n = bezout_n % m_n
        offsets_n = _positive_crt(c, basis, (p-u_n for p in primes), mod)
        labels_n = _positive_crt(c, basis, range(width), mod)
    c.cong(fact * c.nat(bezout_n), 1, m)

    # Every prime factor p of M exceeds U. M divides P, whose value
    # rowwise is in [U,2U). Thus that value is p and M is squarefree.
    offsets = c.nat(offsets_n)
    full.read(offsets, rows=Q)
    P = u + offsets
    c.cong(P, 0, m)
    packed, _ = short.read(c.nat(labels_n), rows=Q)
    E = packed % Q

    # Binomial tail, using R = 1 mod Q. The low-order binomial terms
    # are discarded by division by R^U. D−A is simply 1 when r=1.
    radix = power(c, 2*Q, k, k_n) + 1
    place = power(c, radix, u, u_n)
    expanded = power(c, 1 + radix*((P - 1) % Q), k, k_n)
    A = (expanded // place) % Q
    pk = power(c, P, k, k_n) % Q
    scale = power(c, 2, u, u_n)
    multiplier_n = None
    if c.encoding:
        multiplier_n = (c.val(A) * (((mod + 1) // 2) ** u_n)) % mod
    multiplier = c.nat(multiplier_n)
    c.cong(scale * multiplier, A, Q)
    if c.encoding:
        common = multiplier_n * inverse

    def row_sum(g, z):
        y_n = (c.val(g) * common) % c.val(mk) if c.encoding else None
        y = c.nat(y_n)
        c.lt(y, mk)
        c.cong(y * pk, g * multiplier * mk, Q)
        c.lt((z - 1) * mk, scale * y)
        c.le(scale * y, z * mk)

    row_sum(1, w)
    row_sum(E, power(c, 2, w, width) - 1)

    selectors = {}

    def selector(word):
        # Cache by the symbolic polynomial only. Equal numerical values
        # at encoding time need not agree in arbitrary assignments.
        key = tuple(sorted(c.expr(word).p.items()))
        if key in selectors:
            return selectors[key]
        value = _word_crt(c, basis, word, mod) if c.encoding else None
        s = c.nat(value)
        c.lt(s, Q)
        c.cong(s * s, s, Q)
        row_sum(s * E, word)
        selectors[key] = s
        return s

    for x, y in pairs:
        sx, sy = selector(x), selector(y)
        c.cong(sx * sy, sx, Q)
