from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from group_count import guard, odd, prime_parts
from reverse_coding import affine, prefix
from windows import (density, direct_pair, energies, grid_comparison, kernel,
                     odd_grid, period_phase, report, subsets, valuation)


class Windows(unittest.TestCase):
    def test_affine_odd_grid_both_directions(self):
        for k, lo, hi in [(11, 2, 10), (14, 5, 14), (15, 4, 15)]:
            n = 1 << k
            forward = {}
            for x in odd_grid(n, lo):
                word, values = prefix(n, x, hi)
                if values[-1]:
                    forward[word, values[-1] >> valuation(word)] = x
            reverse = {}
            for word in subsets(lo, hi):
                e = valuation(word)
                den = n >> e
                p, c = affine(word)
                for t in odd_grid(den, hi):
                    if (t-den*c) % odd(p) == 0:
                        x = (-1)**len(word)*(t-den*c)//odd(p)
                        self.assertIn(x, odd_grid(n, lo))
                        reverse[word, t] = x
            self.assertEqual(forward, reverse)

    def test_pair_kernel_full_period_and_suffix(self):
        for left in subsets(3, 7):
            for right in subsets(3, 7):
                q = lcm(period_phase(left)[0], period_phase(right)[0])
                direct = sum(density(left, x)*density(right, x) for x in range(q))
                self.assertEqual(direct, q*kernel(left, right))
                for tail in [(), (7,), (7, 8, 9), (8, 10)]:
                    self.assertEqual(kernel(left+tail, right+tail), odd(prod(tail))*kernel(left, right))

    def test_smaller_modulus_representation(self):
        checks = different = 0
        words = [w for length in (1, 2, 3)
                 for w in combinations(range(3, 15), length)]
        for left in words:
            for right in words:
                if left[-1] <= right[-1]:
                    continue
                simplified = direct_pair(left, right, 3)
                exact = kernel(left, right)
                checks += 1
                if exact != simplified:
                    different += 1
                    # With no extra shared prime, the replacement must be exact.
                    h = gcd(prod(left), prod(right))//gcd(left[-1], right[-1])
                    self.assertTrue(prime_parts(h, 3)[1])
        self.assertGreater(checks, 20000)
        self.assertGreater(different, 100)
        self.assertEqual(direct_pair((7, 11, 183), (45, 52, 61), 3),
                         kernel((7, 11, 183), (45, 52, 61)))

    def test_two_uniform_transitions(self):
        for m in [1, 3, 5, 9, 15, 25, 27, 45, 63]:
            for start in range(m):
                count = [0]*m
                for a in range(m):
                    for b in range(m):
                        count[(1-b*(1-a*start)) % m] += 1
                for y in range(m):
                    self.assertLessEqual(count[y], m*sum(gcd(y-1, m) % d == 0 for d in range(1, m+1)))

    def test_marked_energies_and_grid(self):
        for accept in [lambda w: True, lambda w: guard(w, 3),
                       lambda w: 3 <= len(w) <= 5 and valuation(w) <= 4]:
            row = energies(2, 6, 10, accept)
            self.assertGreater(Fraction(row['total']), 0)
            for k in (12, 16):
                comp = grid_comparison(k, 2, 6, 10, accept)
                self.assertGreater(comp['nonzero'], 0)
        self.assertEqual(energies(4, 4, 11)['total'], '0')
        self.assertEqual(grid_comparison(16, 4, 4, 11)['l1'], '0')

    def test_saved_report(self):
        path = Path(__file__).resolve().parents[1]/'data'/'windows.json'
        self.assertEqual(report(), json.loads(path.read_text()))


if __name__ == '__main__':
    unittest.main()
