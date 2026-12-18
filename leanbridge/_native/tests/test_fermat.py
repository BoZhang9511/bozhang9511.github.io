"""Distinguish a Fermat counterexample from the theorem itself."""
import unittest

from leanbridge.circuit import Circuit, expand, verify
from leanbridge.fermat import COUNTEREXAMPLE, EQUIVALENCE, _relation, counterexample_system
from leanbridge.frontend import check_many


class FermatTests(unittest.TestCase):
    def test_polarity(self):
        goals = [
            (f"(¬ FermatLastTheorem) ↔ ({COUNTEREXAMPLE})", [EQUIVALENCE]),
            (f"FermatLastTheorem ↔ ({COUNTEREXAMPLE})", [EQUIVALENCE]),
        ]
        self.assertEqual(check_many(goals), [[True], [False]])

    def test_pythagorean_control(self):
        # Use a full, numerically feasible height certificate at j = 2048.
        # Its choice does not affect the equations. Only the lower bound on
        # the exponent differs between the control and the production system.
        production = counterexample_system()
        control = _relation(Circuit(), minimum=2).system()
        witness = _relation(Circuit(True), (3, 4, 5, 2), minimum=2, guard_bits=11)
        self.assertEqual(witness.system(), control)
        self.assertEqual(control["variables"], production["variables"])
        self.assertEqual(control["rows"][1:], production["rows"][1:])
        self.assertEqual(production["rows"][0], [[-3], [1, 3], [-1, 4]])
        self.assertLessEqual(max(len(t) - 1 for r in production["rows"] for t in r), 2)
        xs = expand(witness.solution(), max_bits=20_000_000)
        self.assertEqual(xs[:4], [3, 4, 5, 2])
        self.assertTrue(verify(control, xs))
        self.assertFalse(verify(production, xs))
        # Changing n to 3 satisfies the minimum row but breaks its link to
        # the rest of the power certificate.
        xs[3] = 3
        self.assertFalse(verify(production, xs))


if __name__ == "__main__":
    unittest.main()
