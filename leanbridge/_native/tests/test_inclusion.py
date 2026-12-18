"""Regression tests for the equation template, CRT witnesses and Padé digits."""
import unittest
from unittest.mock import patch

from leanbridge.circuit import Circuit, verify
from leanbridge import inclusion


class TestInclusion(unittest.TestCase):
    def test_shape(self):
        # No substitution or test parameter enters this comparison.
        compiler = Circuit()
        x, y = compiler.nat(), compiler.nat()
        inclusion.inclusions(compiler, [(x, y), (x, x)], None)
        for width in (1, 7, 37):
            encoder = Circuit(encoding=True, size=max(64, width))
            x = encoder.nat(1 << (width - 1))
            y = encoder.nat((1 << width) - 1)
            inclusion.inclusions(encoder, [(x, y), (x, x)], width)
            self.assertEqual(compiler.system(), encoder.system())
            self.assertTrue(encoder.solution())

    def test_lifted_idempotents(self):
        # Keep the real lower bound and check every prime-power residue
        # directly. Only small-width, pre-binomial expressions are expanded.
        class Natural:
            lit = staticmethod(int)
            small = staticmethod(int)

        u, primes = inclusion._prime_rows(3)
        m, basis, inverse = inclusion._basis(Natural(), u, primes)
        mk = m**(2*u)
        modulus = mk*mk
        for j, p in enumerate(primes):
            for i, e in enumerate(basis):
                self.assertEqual(e % p**(4*u), int(i == j))
        offset = inclusion._positive_crt(Natural(), basis,
                                         [p-u for p in primes], modulus)
        pk = pow(u + offset, 2*u, modulus)
        self.assertEqual((pk * inverse) % modulus, mk)
        selectors = [inclusion._word_crt(Natural(), basis, x, modulus)
                     for x in range(8)]
        for i, x in enumerate(selectors):
            for j, y in enumerate(selectors):
                self.assertEqual((x*y - x) % modulus == 0, i & j == i)

    def test_small_expansion(self):
        # U=4 is a numerical fixture only. The general construction uses
        # U>=64. To make expansion tractable, pin each exponent to the
        # fixture's value and substitute the corresponding polynomial.
        def fixed_power(c, g, e, exp):
            c.eq(e, exp)
            return g**exp

        valid = [(x, y) for x in range(4) for y in range(4) if x & y == x]
        with patch.object(inclusion, '_MIN_U', 4), \
             patch.object(inclusion, '_prime_rows', return_value=(4, [5, 7])), \
             patch.object(inclusion, 'power', fixed_power):
            for pairs, expected in [(valid, True), ([(1, 2)], False)]:
                c = Circuit(encoding=True, size=64)
                words = [(c.nat(x), c.nat(y)) for x, y in pairs]
                inclusion.inclusions(c, words, 2)
                self.assertEqual(verify(c.system(), c.solution(),
                                        max_bits=2_000_000), expected)


if __name__ == "__main__":
    unittest.main()
