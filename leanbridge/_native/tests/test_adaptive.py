from leanbridge.circuit import Val
import unittest
from unittest.mock import patch

from leanbridge import adaptive, logtrace, expand, verify
from leanbridge.tracer import equality_machine, ACCEPT, E, KEEP, POP
from leanbridge.acceptance import compile_acceptance, replay_acceptance


class AdaptiveTests(unittest.TestCase):
    def test_three_routes(self):
        m = equality_machine()
        a = compile_acceptance(m, 1, "")
        regular = adaptive.encode(m, 1, 1)
        self.assertEqual(a["system"], regular.system())
        self.assertTrue(verify(a["system"], regular.solution()))
        xs = expand(regular.solution())
        self.assertEqual((xs[0],xs[1],xs[2],xs[4],xs[5]), (1,1,0,1,0))
        xs[5] = 1
        self.assertFalse(verify(a["system"], xs))
        with patch.object(adaptive, "choose", return_value="log"):
            branch = adaptive.encode(m, 1, 1)
            self.assertEqual(branch.system(), a["system"])
            self.assertEqual([branch.small(Val(
                branch, branch.outputs[i])) for i in (0,1,2,4,5)], [1,0,0,1,1])
            self.assertTrue(replay_acceptance(a, branch.solution()))
        m = {(0,E,E):(ACCEPT,KEEP,KEEP), (0,E,1):(0,KEEP,POP)}
        a = compile_acceptance(m, 1, "")
        self.assertTrue(replay_acceptance(a, adaptive.encode(m, 1, 4095).solution()))

    def test_large_choice_never_copies_stacks(self):
        # 131072 steps on an equally deep stack. Decide on routing without
        # actually trying to construct that enormous arithmetic assignment.
        m = {(0,E,E):(ACCEPT,KEEP,KEEP), (0,E,1):(0,KEEP,POP)}
        run = logtrace._run(m, 1, (1 << 131072)-1, 131072)
        self.assertEqual(adaptive.choose(m, 1, run), "log")

