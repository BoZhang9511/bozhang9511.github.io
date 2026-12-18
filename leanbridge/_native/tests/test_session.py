import os
import unittest
from leanbridge import (Session, compile_goal, check, encode, decode, Unknown, InvalidGoal,
                        Unsupported, certificates_many)


@unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX")
class ReuseTests(unittest.TestCase):
    def test_mixed_calls(self):
        with Session(""):
            a = compile_goal("∃ n : Nat, n^2 = 4", prelude="", timeout=60)
            with self.assertRaises(Unsupported):
                encode(a, "⟨1, by sorry⟩")
            self.assertEqual(decode(a, encode(a, "⟨2, rfl⟩")), "⟨0x2, by decide⟩")
            with self.assertRaises(InvalidGoal):
                check("Nat", [], "")
            with self.assertRaises(Unknown):
                compile_goal("True", prelude="", proofs=(), refutations=())
            yes, no = certificates_many(["True", "False"], prelude="")
            self.assertEqual(len(yes["proofs"]), 1)
            self.assertTrue(no["refutation"])
            self.assertEqual(check("True", ["by decide", "by sorry"], ""), [True, False])

