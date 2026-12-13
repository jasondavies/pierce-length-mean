from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod, gcd
from pathlib import Path
import unittest

from reverse_coding import affine
from uncapped import adaptive, advance, density_check, divisor_check, report, route
from windows import subsets


class UncappedTests(unittest.TestCase):
    def test_residue_route(self):
        for n in (1, 2, 4, 6, 14, 18, 30, 60, 61, 900):
            for w in combinations(range(1, 12), 4):
                for x in (-107, 0, 1, 17):
                    ns, xs, h = route(n, w, x)
                    p, c = affine(w)
                    self.assertEqual(ns[-1], n//gcd(n, p))
                    self.assertEqual(xs[-1]*prod(h), n*c + (-1)**len(w)*p*x)
                    self.assertEqual(len(xs), len(w)+1)
                    self.assertEqual(len(ns), len(w)+1)

    def test_divisor_release(self):
        higher = 0
        for w in combinations(range(1, 13), 3):
            for x in (-16, -1, 0, 19, 44):
                higher += divisor_check(30, w, x)[2]
        self.assertGreater(higher, 0)

    def test_reverse(self):
        for n in (2, 6, 12, 15, 17, 60):
            for j in (0, 1, 2, 3):
                info = density_check(n, 2, 5, j)
                self.assertLessEqual(Q(info['weighted_energy']), Q(info['reverse_bound']))
                self.assertLessEqual(Q(info['largest_reverse_mass']), 1)

    def test_stopping_boundaries(self):
        for w in subsets(1, 10):
            for m in (1, 2, 4, 8):
                blocks = adaptive([1, 2, 3, 6, 10], w, m)
                self.assertEqual(sum((b[2] for b in blocks), ()), w)
                self.assertTrue(all(len(b[2]) >= m for b in blocks[:-1]))
                self.assertEqual(blocks[-1][1], 10)
        for n in (1, 6, 17, 24, 120):
            for m in (1, 2, 3):
                info = advance([2, 3, 6, 7, 10], n, m)
                self.assertEqual(Q(info['active_masses'][0]), 1)

    def test_data(self):
        path = Path(__file__).resolve().parents[1] / "data" / "uncapped.json"
        self.assertEqual(report(), json.loads(path.read_text()))


if __name__ == '__main__':
    unittest.main()
