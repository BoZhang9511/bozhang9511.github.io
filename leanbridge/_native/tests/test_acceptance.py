"""Real Lean and Mathlib tests for the unbounded machine proposition family."""
import json
import unittest

from leanbridge.acceptance import (
    compile_acceptance, decode_acceptance, encode_acceptance, replay_acceptance,
)
from leanbridge.circuit import expand, verify
from leanbridge.frontend import check
from leanbridge.natural import Unsupported
from leanbridge.tracer import ACCEPT, E, KEEP, POP, PUSH0, PUSH1, equality_machine


class AcceptanceTests(unittest.TestCase):
    def test_mathlib_roundtrip(self):
        # Use the default Mathlib import and its notation. No witness,
        # proof length or execution bound is passed to the compiler.
        artifact = json.loads(json.dumps(compile_acceptance(equality_machine(), 5)))
        proof = "by exact ⟨(2 + 3 : ℕ), 3, rfl⟩"
        solution = encode_acceptance(artifact, proof)
        self.assertTrue(replay_acceptance(artifact, solution))
        dense = expand(json.loads(json.dumps(solution)))
        self.assertTrue(verify(artifact["system"], dense))
        result = decode_acceptance(artifact, solution)
        self.assertEqual(decode_acceptance(artifact, dense), result)
        self.assertNotEqual(result, proof)
        self.assertEqual(check(artifact["goal"], [
            result, "⟨4,3,rfl⟩", "⟨5,2,rfl⟩", "⟨5,4,rfl⟩", "by sorry",
        ], artifact["prelude"]), [True, False, False, False, False])
        dense[0] = 4
        self.assertFalse(verify(artifact["system"], dense))

    def test_unbounded_path(self):
        # This single system permits arbitrarily many ones on stack two.
        machine = {(0, E, E): (ACCEPT, KEEP, KEEP), (0, E, 1): (0, KEEP, POP)}
        artifact = compile_acceptance(machine, 1, "")
        short = encode_acceptance(artifact, "⟨7, 3, by decide⟩")
        self.assertTrue(verify(artifact["system"], short))
        long = encode_acceptance(artifact, "⟨4095, 12, by decide⟩")
        self.assertTrue(replay_acceptance(artifact, long))
        altered = dict(long, outputs=long["outputs"].copy())
        altered["outputs"][-1] = altered["outputs"][0]
        self.assertFalse(replay_acceptance(artifact, altered))
        # Only the short run is expanded. Check that this time the
        # unrestricted branch is active and Lean accepts its decoded proof.
        self.assertEqual(expand({"nodes": long["nodes"], "outputs": long["outputs"][:3]}),
                         [4095, 0, 1])
        self.assertEqual(check(artifact["goal"], [
            decode_acceptance(artifact, short), decode_acceptance(artifact, long),
            "⟨0,1,rfl⟩", "⟨4095,13,rfl⟩",
        ], artifact["prelude"]), [True, True, False, False])
        with self.assertRaises(Unsupported):
            encode_acceptance(artifact, "⟨5, 3, by decide⟩")

    def test_push_pop(self):
        machine = {(0, E, 1): (72, PUSH1, POP),
                   (72, 1, 0): (5, PUSH0, PUSH1),
                   (5, 0, 1): (3, POP, POP),
                   (3, 1, 0): (12, POP, POP),
                   (12, E, E): (ACCEPT, KEEP, KEEP)}
        artifact = compile_acceptance(machine, 1, "", fast=False)
        solution = encode_acceptance(artifact, "⟨5, 5, rfl⟩")
        self.assertEqual(check(artifact["goal"], [
            decode_acceptance(artifact, solution), "⟨7,5,rfl⟩",
        ], artifact["prelude"]), [True, False])


if __name__ == "__main__":
    unittest.main()
