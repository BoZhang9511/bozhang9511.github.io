"""Run the catalog against the pinned Lean kernel and imported Mathlib."""
import unittest

from leanbridge import check_many, certificates_many, decode, encode, verify
from leanbridge.famous import CATALOG, FLT, FLT_EXPANDED


class FamousTests(unittest.TestCase):
    def test_statements(self):
        # A valid goal with no proof candidates yields []. Malformed goals
        # raise InvalidGoal. Iff.rfl additionally checks the precise expansion.
        names = ("flt", "flt-expanded", "abc")
        for k in names:
            self.assertIsNone(CATALOG[k]["proof"])
        jobs = [(CATALOG[k]["goal"], ["by sorry"]) for k in names]
        jobs.append((f"{FLT} ↔ ({FLT_EXPANDED})", ["Iff.rfl"]))
        self.assertEqual(check_many(jobs), [[False], [False], [False], [True]])

    def test_special_cases(self):
        examples = [CATALOG[k] for k in ("flt3", "flt4", "abc-example")]
        goals = [e["goal"] for e in examples]
        proofs = [e["proof"] for e in examples]
        artifacts = certificates_many(goals, proofs=proofs, refutations=())
        for a, p in zip(artifacts, proofs, strict=True):
            self.assertIsNotNone(a)
            self.assertEqual(a["proofs"], [p])
            solution = encode(a, p)
            self.assertTrue(verify(a["system"], solution))
            self.assertEqual(decode(a, solution, recheck=False), p)
            solution[0] += 1
            self.assertFalse(verify(a["system"], solution))


if __name__ == "__main__":
    unittest.main()
