from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
import unittest

from records import (compress, distance, factors, from_state, grid, make_record,
                     marginal, physical_record, possibilities, report, resampled)
from reverse_coding import prefix, words


class RecordsTests(unittest.TestCase):
    def test_cancellation_convention(self):
        for n in range(1, 170):
            for x in range(1, n+1):
                ds, states = prefix(n, x, 18)
                g = 1
                seq = []
                for j, a in enumerate(ds):
                    old = g
                    g = gcd(n, prod(ds[:j+1]))
                    seq.append(g//old)
                    self.assertEqual(states[j+1] % g, 0)
                self.assertEqual(from_state(n, x, 18), (tuple(seq), states[-1]//g))
                self.assertEqual(factors(n, ds), tuple(seq))

    def test_group_multiplicity(self):
        for length in range(1, 6):
            for a, b in ((1, 1), (2, 3), (3, 4), (3, 3), (4, 2)):
                sizes = ((2, a), (3, b))
                candidates = [2**i*3**j for i in range(4) for j in range(3)]
                # Use all products of 2^3 and 3^2 allocated to the positions.
                counts = Counter()
                for i in product(range(4), repeat=length):
                    if sum(i) != 3:
                        continue
                    for j in product(range(3), repeat=length):
                        if sum(j) != 2:
                            continue
                        hs = [candidates[3*r+s] for r, s in zip(i, j)]
                        counts[compress(hs, sizes)] += 1
                for grouped, n in counts.items():
                    self.assertEqual(n, possibilities(grouped, sizes, length))

    def test_fresh_grid_direct(self):
        for n in (12, 48, 90, 216):
            sizes = ((2, 2), (3, 3), (5, 2))
            for start, cut, cutoff in ((2, 3, 7), (3, 5, 8), (2, 6, 15)):
                direct = Counter()
                for digits in words(cut):
                    weight = prod(Fraction(1 if a in digits else a, a+1)
                                  for a in range(1, cut))
                    g = gcd(prod(digits), n)
                    points = [i for i in range(g, n, g) if cut*i < n]
                    if not points:
                        direct[None] += weight
                    for x in points:
                        later, xs = prefix(n, x, cutoff)
                        self.assertTrue(all(a >= cut for a in later))
                        hs = factors(n, digits+later)
                        r = make_record(hs, sum(a < start for a in digits), sizes,
                                        xs[-1]//prod(hs))
                        direct[r] += weight/len(points)
                self.assertEqual(resampled(n, start, cut, cutoff, sizes), direct)

    def test_group_refinement(self):
        for n in (216, 432, 3456):
            for a, b in ((1, 2), (1, 3), (2, 6), (3, 6)):
                sizes = ((2, a), (3, a))
                coarse = ((2, b), (3, b))
                projection = {}
                for x in range(1, n+1):
                    fine = physical_record(n, x, 2, 24, sizes)
                    c = physical_record(n, x, 2, 24, coarse)
                    self.assertEqual(projection.setdefault(fine, c), c)
                d = distance(grid(n, 2, 24, sizes), resampled(n, 2, 5, 24, sizes))
                law, fresh = grid(n, 2, 24, coarse), resampled(n, 2, 5, 24, coarse)
                self.assertLessEqual(distance(law, fresh), d)
                self.assertLessEqual(distance(marginal(law), marginal(fresh)), distance(law, fresh))

    def test_report(self):
        path = Path(__file__).resolve().parents[1] / 'data' / 'records.json'
        self.assertEqual(report(), json.loads(path.read_text()))


if __name__ == '__main__':
    unittest.main()
