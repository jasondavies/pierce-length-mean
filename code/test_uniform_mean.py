from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod
from pathlib import Path
import unittest

from uniform_mean import (advance, comparison, exact_grid, independent, inverse_grid,
                          literal, report, words)


class UniformMeanTests(unittest.TestCase):
    def test_open_grid(self):
        for n in range(1, 100):
            for edges in ((1, 2, 5, 8), (2, 3, 7), (3, 6), (1, 3, 4, 6)):
                for cap in (1, n):
                    self.assertEqual(exact_grid(n, edges, cap), inverse_grid(n, edges, cap))
        # At 1/3 exactly, the grid at cutoff 3 is open and the path is omitted.
        self.assertIsNone(literal(12, 4, (1, 3)))
        self.assertIsNone(literal(12, 4, (1, 3, 7)))
        self.assertEqual(literal(12, 4, (1, 2)), ((0,), 1, 4))

    def test_advance(self):
        for n in (49, 84, 125, 198, 360, 448, 701):
            for cap in (1, n//3, n):
                edges = (1, 3, 5, 6, 9)
                for mid in range(1, len(edges)-1):
                    old = exact_grid(n, edges[:mid+1], cap)
                    self.assertEqual(advance(n, old, edges[mid:], cap), exact_grid(n, edges, cap))

    def test_model(self):
        for n in (1, 2, 24, 49, 210, 997):
            for edges in ((1, 2, 4, 6, 11), (2, 4, 10), (1,)):
                hist = Counter()
                for word in words(edges):
                    positions = [0]*(len(edges)-1)
                    for a in word:
                        positions[sum(x <= a for x in edges)-1] += 1
                    weight = prod(Q(1, a+1) if a in word else Q(a, a+1)
                                  for a in range(edges[0], edges[-1]))
                    hist[tuple(positions), gcd(n, prod(word))] += weight
                self.assertEqual(hist, independent(n, edges, n))
                self.assertEqual(sum(hist.values()), 1)

    def test_overlaps_with_empty_grids(self):
        for n in (2, 6, 12, 13, 24, 36):
            for cap in (1, n):
                result = comparison(n, (1, 2, 3, 4, 6, 9), ((0, 1, 2), (1, 2, 4), (2, 4, 5)), cap)
                self.assertLessEqual(Q(result['actual_error']), Q(result['error_bound']))

    def test_windows(self):
        edges = (1, 2, 3, 5, 6, 7, 9)
        for n in (24, 42, 60, 127, 255, 360):
            for cap in (1, n):
                for last in (5, 6):
                    for lo in (0, 1):
                        result = comparison(n, edges, ((0, 1, 4), (1, 2, 4),
                                                       (2, 3, 5), (3, 4, last)), cap,
                                            ((1, 4, lo, 2), (2, 4, 0, 1), (2, 5, 0, 2),
                                             (3, last, lo, 1), (4, 6, 0, 2)))
                        self.assertLessEqual(Q(result['actual_error']), Q(result['error_bound']))

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'uniform_mean.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
