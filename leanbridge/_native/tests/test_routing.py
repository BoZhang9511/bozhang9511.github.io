"""Check packed switching, dilation and template invariance."""
from random import Random
import unittest
from unittest.mock import patch

from leanbridge import routing
from leanbridge.circuit import Circuit, verify
from leanbridge.inclusion import inclusions
from leanbridge.routing import Routing, _pack


def _fixed_power(c, g, e, n):
    """Evaluate the actual exponent for standalone numerical fixtures."""
    c.eq(e, n)
    return g**n


class RoutingTests(unittest.TestCase):
    def test_unbounded_template(self):
        # Use production powers and production inclusions. Expanding these
        # large graphs is intentionally separate from this shape check.
        for s, d in ((None, None), (1, 2), (2, 5)):
            c = Circuit(encoding=s is not None)
            pairs = []
            router = Routing(c, pairs, c.nat(s), c.nat(d))
            router.dilate(c.nat(1))
            router.permute(c.nat(1), c.nat(1), list(range(1 << s)) if s else None)
            inclusions(c, pairs, router.width)
            if s is None:
                template = c.system()
            else:
                self.assertEqual(c.system(), template)
                self.assertGreater(len(c.solution()["nodes"]), 0)
        self.assertLessEqual(max(len(t)-1 for r in template["rows"] for t in r), 2)

    @patch.object(routing, "power", _fixed_power)
    def test_numerical_stages(self):
        rng = Random(9511)
        for s in range(1, 7):
            n = 1 << s
            for d in (1, 2, 9):
                c, pairs = Circuit(True), []
                router = Routing(c, pairs, c.nat(s), c.nat(d))
                for x in (0, (1 << n)-1, rng.randrange(1 << n)):
                    spread = router.dilate(c.nat(x))
                    c.eq(spread, _pack([(x >> i) & 1 for i in range(n)], d))
                for _ in range(2):
                    a = [rng.randrange(1 << d) for _ in range(n)]
                    pi = rng.sample(range(n), n)
                    b = [0]*n
                    for i, j in enumerate(pi):
                        b[j] = a[i]
                    router.permute(c.nat(_pack(a, d)), c.nat(_pack(b, d)), pi)
                self.assertTrue(verify(c.system(), c.solution()))
                for x, y in pairs:
                    a, b = c.small(x), c.small(y)
                    self.assertTrue(0 <= a <= b < 1 << router.width)
                    self.assertEqual(a & b, a)

    @patch.object(routing, "power", _fixed_power)
    def test_bad_route(self):
        c = Circuit(True)
        router = Routing(c, [], c.nat(2), c.nat(3))
        with self.assertRaises(ValueError):
            router.dilate(16)
        with self.assertRaises(ValueError):
            router.permute(1, 1, [1, 2, 3, 1])
        c = Circuit(True)
        router = Routing(c, [], c.nat(2), c.nat(3))
        router.permute(c.nat(1), c.nat(0), [0, 1, 2, 3])
        self.assertFalse(verify(c.system(), c.solution()))


if __name__ == "__main__":
    unittest.main()

