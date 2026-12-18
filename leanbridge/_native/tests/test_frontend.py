"""Integration tests. Run `lake env python3 -m unittest tests.test_frontend -v`
from a Lean 4.24 project with Mathlib 4.24 built and leanbridge importable.
"""

import unittest

from leanbridge.frontend import check, check_both, check_many, FrontendError, InvalidGoal


class LeanFrontendTests(unittest.TestCase):
    def test_terms_and_context(self):
        prelude = """
namespace LocalExample
variable (P : Prop) (bad : False)
local notation "MyTrue" => True
"""
        self.assertEqual(
            check_many([
                ("MyTrue", ["True.intro", "by decide", "by native_decide", "by sorry",
                            "by admit", "by broken()", "by exact True.intro\n#eval 1",
                            "by exact absent", "by exact?", "by trivial"]),
                ("False", ["by exact bad", "False.elim bad", "by decide", "by sorry"]),
                ("P ∧ True → True ∧ P", ["And.symm", "fun h => ⟨True.intro, h.1⟩"]),
                ("∀ (α : Type _) (a : α), a = a", ["fun _ _ => rfl"]),
                ("∀ n : Nat, (match n with | 0 => True | _ => True)",
                 ["by\n  intro n\n  cases n <;> trivial"]),
                ("True", []),
            ], prelude),
            [[True, True, False, False, False, False, False, False, True, True],
             [False] * 4, [True, True], [True], [True], []],
        )

    def test_axioms(self):
        self.assertEqual(
            check("False", ["forbidden", "catastrophe", "by exact False.elim catastrophe"],
                  "axiom forbidden : False\ntheorem catastrophe : False := forbidden"),
            [False, False, False],
        )

    def test_invalid_goal(self):
        with self.assertRaises(InvalidGoal):
            check("Nat", ["0"], "")
        with self.assertRaises(InvalidGoal):
            check("NoSuchProposition", ["by sorry"], "")
        with self.assertRaises(InvalidGoal):
            check("True\naxiom attack : False", ["by trivial"], "")
        with self.assertRaises(InvalidGoal):
            check("(by sorry : Prop)", [], "")

    def test_positive_and_negative(self):
        # Even a locally redefined negation symbol cannot change the goal.
        results = check_both(
            ["True", "False", "2 + 2 = 5", "∀ a : Nat, a = a"],
            ["by decide", "by simp"], ["by decide", "by simp"],
            'local notation:40 "¬" p:40 => (True ∨ p)', timeout=None,
        )
        self.assertEqual(results, [
            ([True, True], [False, False]), ([False, False], [True, True]),
            ([False, False], [True, True]), ([False, True], [False, False]),
        ])

    def test_timeout(self):
        with self.assertRaises(FrontendError):
            check("True", ["by trivial"], "", timeout=0.001)

    def test_mathlib(self):
        jobs = [
            ("∀ x y : ℝ,\n  (x + y)^2 = x^2 + 2*x*y + y^2",
             ["by\n  intro x y\n  ring", "fun x y => by ring_nf", "by intro x y; rfl"]),
            ("∀ (E : Type) [NormedAddCommGroup E] (x y : E), ‖x + y‖ ≤ ‖x‖ + ‖y‖",
             ["by\n  intro E inst x y\n  exact norm_add_le x y", "by intro E inst x y; rfl"]),
            ("Nat.Prime 2", ["Nat.prime_two", "by exact Nat.prime_three"]),
            ("∀ n : ℕ, n + 2 ≤ 2 * n + 2", ["by omega", "by simp only"]),
            ("∀ (p : Prop), p ∨ ¬p", ["Classical.em", "fun p => by tauto"]),
            ("3 + 2 = (6 : ℕ)", ["by decide", "by norm_num", "by sorry"]),
        ]
        self.assertEqual(check_many(jobs),
                         [[True, True, False], [True, False], [True, False], [True, False],
                          [True, True], [False, False, False]])


if __name__ == "__main__":
    unittest.main()
