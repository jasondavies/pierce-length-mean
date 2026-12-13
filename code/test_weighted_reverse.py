from collections import Counter, defaultdict
from fractions import Fraction
import json
from math import comb, gcd
from pathlib import Path
import unittest

from weighted_reverse import (bonferroni, local_report, local_table, omega_z,
                              pairs, report, reverse_options, small_primes,
                              stationary_weights, upper_count)


class WeightedReverse(unittest.TestCase):
    def test_stationary_product(self):
        for p in small_primes(17):
            modulus = p*p
            weights = stationary_weights(p)
            self.assertEqual(sum(weights), modulus*(p+1))
            result = Counter()
            for x, weight in enumerate(weights):
                for a in range(modulus):
                    result[(1-a*x) % modulus] += weight
            self.assertEqual([result[x] for x in range(modulus)],
                             [w*modulus for w in weights])
            self.assertEqual(set(weights[0::p]), {p})
            for r in range(p):
                self.assertEqual(sum(weights[r::p]), (1+(r == 1))*modulus)

    def test_conditional_moments(self):
        cases = set()
        for u, v in pairs(17, 2):
            self.assertEqual(gcd(u, v), 1)
            for p in small_primes(17):
                cases.add('u' if u % p == 0 else 'v' if v % p == 0
                          else 'equal' if (u-v) % p == 0 else 'generic')
                row = local_report(p, u, v)
                self.assertLessEqual(Fraction(row['moment']), Fraction(row['upper']))
                joint = local_table(p, u, v)
                prob = sum(joint.values())
                first = sum(mass*i for (i, _), mass in joint.items()) / prob
                second = sum(mass*j for (_, j), mass in joint.items()) / prob
                self.assertEqual(first, 1 if (u*v) % p == 0 else Fraction(2, p+1))
                self.assertEqual(second, 0 if u % p == 0 else Fraction(1, p)
                                 if v % p == 0 else Fraction(1+((u-v) % p == 0), p+1))
        self.assertEqual(cases, {'u', 'v', 'equal', 'generic'})

    def test_truncations_include_nonexact_cases(self):
        for cap in range(1, 5):
            for y in range(80):
                weight = upper_count(y, cap)
                self.assertTrue((1 << min(cap, y)) <= weight <= (1 << y))
                extra = bonferroni(y, cap) - Fraction(1, 1 << y)
                self.assertTrue(0 <= extra <= Fraction(comb(y, 10*cap+1), 1 << (10*cap+1)))
                if y > 10*cap:
                    self.assertGreater(extra, 0)

    def test_forward_grouping_and_reverse_weights(self):
        # Independent metadata: strip exactly one copy of each small prime.
        for k, bound, z, cap in [(8, 8, 7, 1), (12, 45, 13, 1),
                                 (15, 80, 17, 2), (17, 128, 23, 3)]:
            n = 1 << k
            by_r = defaultdict(dict)
            for m in range(1, n+1):
                a, r = divmod(n, m)
                if r and a < bound:
                    tail = a
                    for p in small_primes(z):
                        if tail % p == 0:
                            tail //= p
                    # Matching tails must also match the set of repeated primes.
                    key = (a.bit_length(), tail)
                    by_r[r][a] = (key, upper_count(omega_z(n-m, z), cap))
            for r in range(1, n//2):
                options = reverse_options(n, r, bound, z, cap)
                self.assertEqual(set(options), set(by_r[r]))
                for a, (weight, size, rest) in options.items():
                    self.assertGreater(weight, 0)
                    if omega_z(a, z) > cap:
                        self.assertEqual((size, rest), (0, 0))
                        continue
                    key, own = by_r[r][a]
                    group = {d: w for d, (other, w) in by_r[r].items()
                             if key == other and omega_z(d, z) <= cap}
                    self.assertEqual((size, rest), (len(group), sum(group.values())-own))
                    for other, value in group.items():
                        self.assertEqual(weight*value, options[other][0]*own)
                self.assertLessEqual(sum(row[0] for row in options.values()), 1)

    def test_saved_report(self):
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(report(), json.loads((root/'data/weighted_reverse.json').read_text()))


if __name__ == '__main__':
    unittest.main()
