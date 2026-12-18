"""Power gadget tests. Set LEANBRIDGE_LARGE_TESTS=1 for the full expansion."""
import os
import unittest
from fractions import Fraction

from leanbridge.circuit import Circuit, expand, verify
from leanbridge.power import _double, _height_guard, _INVERSES, _pell, power


class TestPower(unittest.TestCase):
    def test_pell(self):
        for base in (4, 7, 31, 1 << 84):
            s, t = 0, 1
            for e in range(65):
                self.assertEqual(_pell(base, e), (s, t))
                self.assertEqual(s*s+t*t, 1+base*s*t)
                self.assertEqual((s-e) % (base-2), 0)
                s, t = t, base*t-s

    def test_elliptic_doubling(self):
        # Compare both reduced fractions with independent affine point
        # doubling and addition of G, starting from 2G=(1,0).
        state = (1, 1, -1, 1, 1, 0, 0, 1)
        x, y = Fraction(1), Fraction(0)
        for fixes in _INVERSES[:7]:
            slope = (3*x*x-1)/(2*y+1)
            xx = slope*slope - 2*x
            x, y = xx, slope*(x-xx) - y - 1
            z = (y/x)**2 - x
            state = _double(state, fixes)
            a, b, d, f, u, v, r, s = state
            self.assertEqual((a, b), (x.numerator, x.denominator))
            self.assertEqual((d, f), (z.numerator, z.denominator))
            self.assertEqual(u*a+v*b, 1)
            self.assertEqual(r*d+s*f, 1)
            self.assertEqual((a*d+b*f)**2, b*f*(a*f+b*d))

    def test_pell_equations(self):
        # Isolate the power equations with fixed bounds. The separate
        # expansion test below includes the actual height constraints.
        for g, e in ((2, 0), (1, 9), (3, 5), (12345, 4)):
            for error in (0, 1):
                c = Circuit(encoding=True, size=64)
                c._guard = 1 << 128, 1 << 4096
                # Change both Pell indices and the claimed power together,
                # leaving the actual exponent input alone.
                y = power(c, c.nat(g), c.nat(e), e + error)
                self.assertEqual(c.small(y), g**(e + error))
                self.assertEqual(verify(c.system(), c.solution()), error == 0)

    def test_shape(self):
        # Neither the power exponent nor the witness scalar is part of
        # the emitted system, including when the exponent is zero.
        c = Circuit()
        power(c, c.nat(), c.nat(), None)
        for g, e in ((2, 0), (1, 13), (37, 1000000)):
            w = Circuit(encoding=True, size=64)
            power(w, w.nat(g), w.nat(e), e)
            self.assertEqual(c.system(), w.system())

    @unittest.skipUnless(os.environ.get("LEANBRIDGE_LARGE_TESTS") == "1",
                         "set LEANBRIDGE_LARGE_TESTS=1 for expansion")
    def test_full_expansion(self):
        compiler = Circuit()
        _height_guard(compiler)
        c = Circuit(encoding=True, size=64)
        _height_guard(c, bits=11)  # j=2048 and L=204 meet the real cutoff.
        for g, e in ((1, 9), (2, 0), (3, 5), (12345, 4)):
            compiler.eq(power(compiler, g, e, None), g**e)
            c.eq(power(c, g, e, e), g**e)
        self.assertEqual(c.system(), compiler.system())
        assignment = expand(c.solution(), max_bits=20_000_000)
        self.assertTrue(verify(compiler.system(), assignment))
        assignment[0] = 1  # V must be at least 2^128.
        self.assertFalse(verify(compiler.system(), assignment))


if __name__ == "__main__":
    unittest.main()
