"""Unbounded two-stack backend and exact direct branch regression tests."""
import unittest

from leanbridge.circuit import expand, verify
from leanbridge.tracer import (
    ACCEPT, E, KEEP, POP, PUSH0, PUSH1,
    compile_machine, encode, equality_machine, extract, run,
)


class TestTracer(unittest.TestCase):
    def test_unrestricted_shared_system(self):
        # One fixed proposition, all proof lengths, no supplied time bound.
        machine = {(0, E, E): (ACCEPT, KEEP, KEEP),
                   (0, E, 0): (0, KEEP, POP)}
        system = compile_machine(machine, 1).system()
        self.assertLessEqual(max(len(t)-1 for r in system["rows"] for t in r), 2)
        for proof in (1, 8, 128):
            witness = encode(machine, 1, proof)
            self.assertEqual(system, witness.system())
            self.assertEqual(extract(witness.solution()), proof)
        with self.assertRaises(ValueError):
            encode(machine, 1, 10)

    def test_both_branches(self):
        # Choose the ordinary fast path first and the unbounded fallback
        # next. The compiler receives no proof in either case.
        machine = {(0, E, E): (ACCEPT, KEEP, KEEP),
                   (0, E, 1): (0, KEEP, POP)}
        system = compile_machine(machine, 1, fast=True).system()
        self.assertLessEqual(max(len(t)-1 for r in system["rows"] for t in r), 3)
        short = encode(machine, 1, 31, fast=True)
        self.assertEqual(system, short.system())
        dense = expand(short.solution())
        self.assertEqual(dense[:3], [31, 1, 0])
        self.assertTrue(verify(system, dense))
        self.assertEqual(extract(dense), 31)
        for index, bad in [(0, 30), (1, 0), (1, 2), (2, 1)]:
            tampered = dense.copy()
            tampered[index] = bad
            self.assertFalse(verify(system, tampered))
        long = encode(machine, 1, 4095, fast=True)
        self.assertEqual(system, long.system())
        self.assertEqual(extract(long.solution()), 4095)
        self.assertEqual(expand({"nodes": long.nodes, "outputs": long.outputs[:3]}),
                         [4095, 0, 1])

    def test_push_pop_and_carry(self):
        # Exercise state recoding, both push bits and both kinds of pop.
        machine = {(0, E, 1): (72, PUSH1, POP),
                   (72, 1, 0): (5, PUSH0, PUSH1),
                   (5, 0, 1): (3, POP, POP),
                   (3, 1, 0): (12, POP, POP),
                   (12, E, E): (ACCEPT, KEEP, KEEP)}
        trace = run(machine, 1, 5)
        self.assertEqual(trace.final, (1, 1))
        system = compile_machine(machine, 1, fast=True).system()
        witness = encode(machine, 1, 5, fast=True)
        self.assertTrue(verify(system, witness.solution()))
        self.assertFalse(verify(compile_machine(machine, 2, fast=True).system(),
                                witness.solution()))
        with self.assertRaises(ValueError):
            encode(machine, 1, 7, fast=True)

    def test_equal_stack_codes(self):
        machine = equality_machine()
        for x in (1, 2, 11, 213):
            c = encode(machine, x, x, fast=True)
            self.assertTrue(verify(c.system(), c.solution()))
            with self.assertRaises(ValueError):
                run(machine, x, x + 1)

    def test_bad_program_and_simulator_limit(self):
        invalid = {(0, E, E): (ACCEPT, POP, KEEP)}
        with self.assertRaises(ValueError):
            compile_machine(invalid, 1)
        with self.assertRaises(ValueError):
            compile_machine({}, 0)
        loop = {(0, E, E): (0, KEEP, KEEP)}
        with self.assertRaises(TimeoutError):
            encode(loop, 1, 1, max_steps=5)


if __name__ == "__main__":
    unittest.main()
