"""Exercise the packed memory verifier with and without huge arithmetic data."""
from random import Random
from unittest import TestCase
from unittest.mock import patch

from leanbridge import logtrace, routing
from leanbridge.circuit import expand, verify
from leanbridge.tracer import (ACCEPT, E, KEEP, POP, PUSH0, PUSH1,
                               equality_machine, run)


def _power(c, base, exponent, n):
    """Fixed exponent fixture, used only for small numerical evaluation."""
    c.eq(exponent, n)
    return base**n


def _include(c, pairs, width):
    """Evaluate each required inclusion independently for this fixture."""
    for x, y in pairs:
        a, b = c.small(x), c.small(y)
        c.eq(0, int(not (0 <= a <= b and b.bit_length() <= width and a & b == a)))


class LogTraceTests(TestCase):
    def test_full_shape(self):
        # Same first input, arbitrarily many initial ones on the second stack.
        machine = {(0, E, E): (ACCEPT, KEEP, KEEP), (0, E, 1): (0, KEEP, POP)}
        sys = logtrace.compile_machine(machine, 1).system()
        self.assertLessEqual(max(len(t)-1 for r in sys["rows"] for t in r), 2)
        for y in (1, 3):
            c = logtrace.encode(machine, 1, y)
            self.assertEqual(sys, c.system())
            self.assertEqual(expand({"nodes": c.nodes, "outputs": c.outputs[:3]}),
                             [y, y.bit_length(), y.bit_length()])
        with self.assertRaises(ValueError):
            logtrace.encode(machine, 1, 2)

    def test_simulation_guard(self):
        with self.assertRaises(TimeoutError):
            logtrace.encode({(0, E, E): (0, KEEP, KEEP)}, 1, 1, max_steps=5)
        with self.assertRaises(ValueError):
            logtrace.compile_machine({(0, E, E): (ACCEPT, POP, KEEP)}, 1)


@patch.object(logtrace, "inclusions", _include)
@patch.object(logtrace, "power", _power)
@patch.object(routing, "power", _power)
class MemoryChecks(TestCase):
    def test_empty_equal_and_padding(self):
        for value in [1, 2, 7, 13, 70, 330, 0b101100101010011001]:
            c = logtrace.encode(equality_machine(), value, value)
            xs = expand(c.solution())
            self.assertTrue(verify(c.system(), xs))
            self.assertEqual(xs[0], value)
            self.assertEqual(xs[2], value.bit_length())
            for j in [0, 1, 2]:
                changed = xs.copy()
                changed[j] += 1
                self.assertFalse(verify(c.system(), changed))

    def test_random_run(self):
        rng = Random(25321)
        for n in [1, 2, 3, 4, 6, 7, 8, 12, 16, 22, 30]:
            x, y = rng.randrange(1, 64), rng.randrange(1, 64)
            machine = {}
            for q in range(n):
                for a in (E, 0, 1):
                    for b in (E, 0, 1):
                        def action(top):
                            return rng.choice([KEEP, PUSH0, PUSH1] + [POP]*(top != E)*2)
                        machine[q, a, b] = (q+1 if q < n-1 else ACCEPT, action(a), action(b))
            expected = run(machine, x, y).steps
            actual = logtrace._run(machine, x, y, max_steps=n)
            self.assertEqual(actual.keys, [r[0] for r in expected])
            c = logtrace.encode(machine, x, y)
            self.assertTrue(verify(c.system(), c.solution()))

    def test_forged_reads(self):
        m = {(0, E, E): (1, PUSH0, PUSH1),
             (1, 0, 1): (2, POP, POP), (1, 1, 1): (2, POP, POP),
             (2, E, E): (ACCEPT, KEEP, KEEP), (2, 0, E): (ACCEPT, KEEP, KEEP)}
        c = logtrace.encode(m, 1, 1)
        self.assertTrue(verify(c.system(), c.solution()))
        # All individual rules are legal. One forgery changes a pushed bit,
        # the other invents a bit at the initial sentinel after a pop.
        for i, key in [(1, (1, 1, 1)), (2, (2, 0, E))]:
            r = logtrace._run(m, 1, 1, None)
            r.keys[i] = key
            bad = logtrace._build(m, 1, r)
            self.assertFalse(verify(bad.system(), bad.solution()))
