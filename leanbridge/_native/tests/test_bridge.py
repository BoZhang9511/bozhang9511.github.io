"""End-to-end tests using real Lean, checked equations, and replay."""
import unittest

from leanbridge import (compile_goal, via_equivalence, certificates_many, encode, decode,
                        Unknown, check_many, verify, Unsupported)
from leanbridge.files import loads, dumps


class BridgeTests(unittest.TestCase):
    def test_existential_mathlib(self):
        g = "∃ x y : ℕ, x^2 + y^2 = 25 ∧ 0 < x ∧ x < y"
        a = compile_goal(g)
        self.assertEqual(a["mode"], "natural")
        self.assertEqual(a["system"]["variables"], 4)
        self.assertEqual(len(a["system"]["rows"]), 3)
        xs = encode(a, "by\n  refine ⟨1 + 2, 4, ?_⟩\n  norm_num")
        self.assertEqual(xs, [3,4,2,0])
        self.assertEqual(decode(a, xs), "⟨0x3, 0x4, by decide⟩")
        for bad in ([4,3,3,-2], [3,4,2,1], [3,4,2], [0,5,0,4], [3,4,2,False]):
            with self.assertRaises(ValueError):
                decode(a, bad, recheck=False)

    def test_equivalence(self):
        a = via_equivalence("(5 : Nat) ∣ 30", "∃ n : Nat, 30 = 5*n", "Iff.rfl", prelude="")
        self.assertEqual(encode(a, "⟨6, rfl⟩"), [6])
        self.assertIn("Iff.mpr", decode(a, [6]))

    def test_certificate_mathlib(self):
        gs = ["∀ x y : ℝ, (x+y)^2 = x^2 + 2*x*y + y^2", "Nat.Prime 2",
              "∀ n : ℕ, n + 2 ≤ 2*n + 2",
              "∀ (V : Type) [NormedAddCommGroup V] (x y : V), ‖x+y‖ ≤ ‖x‖+‖y‖",
              "False", "2 + 2 = (5 : ℕ)"]
        ps = ["by intros; ring", "Nat.prime_two", "by omega",
              "fun _ _ x y => norm_add_le x y", "by decide", "by norm_num", "by sorry"]
        artifacts = certificates_many(gs, proofs=ps)
        jobs = []
        for a, p in zip(artifacts[:4], ps):
            self.assertIsNotNone(a)
            self.assertNotIn("by sorry", a["proofs"])
            a = loads(dumps(a))
            xs = encode(a, p)
            self.assertTrue(verify(a["system"], xs))
            self.assertEqual(decode(a, xs, recheck=False), p)
            jobs.append((a["goal"], [decode(a, xs, recheck=False)]))
            xs[0] += 1
            self.assertFalse(verify(a["system"], xs))
        self.assertEqual(check_many(jobs), [[True]]*4)
        for a in artifacts[4:]:
            self.assertTrue(a["refutation"])
            self.assertFalse(verify(a["system"], []))

    def test_inconclusive(self):
        with self.assertRaises(Unknown):
            compile_goal("True", prelude="", proofs=("by sorry",), refutations=())

    def test_invalid_proof_and_other_valid_proof(self):
        a = compile_goal("True", prelude="", proofs=["True.intro"])
        with self.assertRaises(ValueError):
            encode(a, "by sorry")
        self.assertEqual(decode(a, encode(a, "by trivial"), recheck=False), "True.intro")

    def test_invalid_witness(self):
        a = compile_goal("∃ n : Nat, n*n = 2", mode="natural", prelude="")
        with self.assertRaises(Unsupported):
            encode(a, "⟨1, by sorry⟩")
        self.assertFalse(verify(a["system"], [1]))

    def test_custom_notation(self):
        a = compile_goal("∃ n : Nat, n ⊕ₙ 2 = 7", mode="natural",
                         prelude='local infixl:65 " ⊕ₙ " => Nat.add')
        self.assertEqual(encode(a, "⟨5, rfl⟩"), [5])
        self.assertTrue(decode(a, [5]))


if __name__ == "__main__":
    unittest.main()
