from collections import Counter
from fractions import Fraction
import json
from math import comb
from pathlib import Path
import unittest

from dyadic import trajectory, v2
from grid_profile import (band_counts, class_restarted, examples, exceptional,
                          forward_restarted, odd_band)
from odd_visit_weights import OddVisitWeights


class GridProfile(unittest.TestCase):
    def test_future_set_and_caps(self):
        for k in range(4, 11):
            for d in range(2, k):
                band = odd_band(k, d)
                for h in (1, 2, 3):
                    result = band_counts(k, d, h)
                    missed = result['all_visits']-result['capped']
                    self.assertEqual(set(missed), exceptional(k, d, h))
                    self.assertGreaterEqual(result['hits'], result['long_runs'])
                    odd = band_counts(k, d, h, True)
                    self.assertLessEqual(set(odd['all_visits']-odd['capped']),
                                         set(missed))
                    literal = Counter()
                    for b in range(1, (1 << k)+1):
                        runs = [(m, mu) for m, _, _, mu, _ in trajectory(k, b)
                                if mu in band]
                        for m, mu in runs:
                            self.assertEqual(v2(m), v2(runs[0][0]))
                        literal.update(mu for _, mu in runs[-h:])
                    self.assertEqual(literal, result['capped'])

    def test_full_occupation_vs_ancestor_formula(self):
        engine = OddVisitWeights(63)
        for k in range(6, 11):
            for d in range(2, min(k, 7)):
                full = band_counts(k, d, 2)['all_visits']
                for mu in odd_band(k, d):
                    q = (1 << k)//mu
                    residue = mu*pow(1 << k, -1, engine.periods[q])
                    self.assertEqual(full[mu], engine.weight(q, residue))
        engine.count.cache_clear()

    def test_restarted_visits_by_classes(self):
        for k, d in ((8, 3), (9, 4), (10, 4)):
            for v in range(d):
                for j in range(v+1):
                    for cutoff in (1, 1 << (d-v-1)):
                        for cap in (0, 1, 3, 8):
                            args = (k, d, j, v, cutoff, cap)
                            self.assertEqual(forward_restarted(*args),
                                             class_restarted(*args))

    def test_binomial_transfer_bounds(self):
        rho = Fraction(9, 8)
        for n in range(25):
            for t in range(12):
                bound = sum(comb(n, i)*(rho-1)**i for i in range(t+1))/rho**t
                self.assertGreaterEqual(bound, n >= t)
                even = sum(comb(n, i)*Fraction(-1, 2)**i for i in range(2*t+1))
                actual = Fraction(1, 2**n)
                self.assertGreaterEqual(even, actual)
                self.assertLessEqual(even-actual, Fraction(comb(n, 2*t+1), 2**(2*t+1)))

    def test_saved_examples(self):
        path = Path(__file__).resolve().parents[1]/"data"/"grid_profile.json"
        self.assertEqual(examples(), json.loads(path.read_text()))


if __name__ == "__main__":
    unittest.main()
