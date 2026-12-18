from itertools import islice
import unittest

from leanbridge import (compile_goal, encode, decode, verify, decode_promised,
                        Unsupported)
from leanbridge.acceptance import compile_acceptance, replay_acceptance
from leanbridge.circuit import Circuit, expand
from leanbridge.diophantine import build, from_witnesses
from leanbridge.files import loads, dumps
from leanbridge.recovery import _vectors
from leanbridge.tracer import E, POP, KEEP, ACCEPT


class AdditionalTests(unittest.TestCase):
    def test_opaque(self):
        a = compile_goal("∃ x : Nat, x = 5", prelude="", mode="natural")
        p = "Classical.choice (show Nonempty (∃ x : Nat, x = 5) from ⟨⟨5, rfl⟩⟩)"
        with self.assertRaises(Unsupported):
            encode(a, p, search=False)
        self.assertEqual(encode(a, p), [5])
        self.assertEqual(list(islice(_vectors(2), 6)),
                         [[0,0],[0,1],[1,0],[0,2],[1,1],[2,0]])

    def test_replay_large(self):
        m = {(0,E,E):(ACCEPT,KEEP,KEEP), (0,E,1):(0,KEEP,POP)}
        a = compile_acceptance(m, 1, "")
        s = encode(a, "⟨4095, 12, by decide⟩")
        self.assertTrue(replay_acceptance(a, s))
        with self.assertRaises(OverflowError):
            verify(a["system"], s)
        self.assertEqual(decode(a, s), decode_promised(a, s))
        s["nodes"].append(["lit","0x5"])
        self.assertFalse(replay_acceptance(a, s))
        with self.assertRaises(ValueError):
            decode(a, s, recheck=False)

    def test_disjunction(self):
        x, y = ["var", 0], ["var", 1]
        spec = {"arity":2, "body":["or", ["and", ["lt", x, y],
                ["eq", ["pow", y, 4], ["lit", 81]]], ["le", y, ["lit", 1]]]}
        system = build(spec).system()
        for i in range(6):
            for j in range(6):
                if (i < j and j == 3) or j <= 1:
                    self.assertTrue(verify(system, from_witnesses(spec, [i,j])))
                else:
                    with self.assertRaises(ValueError):
                        from_witnesses(spec, [i,j])

    def test_arithmetic(self):
        for x in range(-6,7):
            c = Circuit(True)
            v = c.signed(x)
            c.eq(v//3, x//3)
            c.eq(v%3, x%3)
            c.eq(abs(v), abs(x))
            c.le(v, 6)
            c.cong(v, x+9, 3)
            c.eq((v+2)**5, (x+2)**5)
            self.assertTrue(verify(c.system(), c.solution()))
            self.assertTrue(verify(c.system(), expand(c.solution())))
            c.lt(6, v)
            self.assertFalse(verify(c.system(), c.solution()))

    def test_serialization(self):
        obj = {"x":[2**70000, -1, -7**8000, "ℕ"]}
        self.assertEqual(loads(dumps(obj)), obj)
        self.assertFalse(verify({"variables":1, "rows":[]},
                                {"nodes":[["+",0,0]], "outputs":[0]}))


if __name__ == "__main__":
    unittest.main()

