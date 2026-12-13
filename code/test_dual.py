from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
import json
from math import gcd, prod
from pathlib import Path
import unittest

from dual import crt_phases, exponents, normal_shifts, phases, report


class DualTests(unittest.TestCase):
    def test_complete_sums(self):
        for factors in permutations((4, 3, 5)):
            q = prod(factors)
            pairs = [(x, y) for x, y in product(range(q), repeat=2)
                     if x*y % q == 1]
            for k, c in product(range(q), (0, 1, -3, 10)):
                direct = Counter((k*x+c*y) % q for x, y in pairs)
                self.assertEqual(crt_phases(factors, c, k), direct)
                self.assertEqual(crt_phases(factors, -c, -k), direct)

    def test_zero_argument(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
            for c in range(1, p):
                self.assertEqual(phases(p, c, 0), Counter(range(1, p)))

    def test_shifts(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
            self.assertEqual(normal_shifts(p), +Counter({
                '1111': (p-1)*(p-3), '112': 2*(p-1)}))
            for a, b in product(range(p), repeat=2):
                shifts = Counter((0, a, b, (a+b) % p))
                self.assertEqual(any(c % 2 for c in shifts.values()),
                                 gcd(a*b, p) == 1)
        self.assertEqual(normal_shifts(2), {'22': 1})

    def test_scales(self):
        for j in range(401):
            u = F(400+j, 2800)
            row = {k: F(v) for k, v in exponents(u).items()}
            self.assertGreaterEqual(row['saving'], 0)
            for label in ('first_shift_over_D', 'second_shift_over_D', 'D_over_q3'):
                self.assertLess(row[label], 0)
            self.assertLessEqual(row['phase_variation'], 0)
            self.assertLessEqual(row['completed_sum_over_target'], 0)
        b, k = F(3, 14), F(1, 28)
        self.assertEqual((1+b)/2-k, 1-2*b)
        self.assertEqual(1/(2-b/2), F(28, 53))

    def test_stationary_point(self):
        for i, j in product(range(2, 41), repeat=2):
            t, v = F(i, 10)**2, F(j, 10)**2
            z = F(i*j, 100)-F(10, i)
            self.assertEqual(1/t+v*t, z*z+F(j, 5))
            if i*i*j == 1000:
                self.assertEqual(z, 0)
                self.assertEqual(v-1/t**2, 0)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'dual.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
