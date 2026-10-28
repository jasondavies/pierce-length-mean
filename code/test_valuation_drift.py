import csv
from fractions import Fraction
import json
from math import log, pi, prod
from pathlib import Path
import unittest

from dyadic import trajectory, v2
from test_occupation import prefixes
from valuation_drift import constant_certificate, drift_profile, euler_integral, exact_rows, trajectory_drift


class ValuationDrift(unittest.TestCase):
    def test_terminal_identity_against_nonterminal_costs(self):
        for k in range(1, 10):
            for b in range(1, (1 << k)+1):
                direct = sum(1-v2(q) for _, q, r, _, _ in trajectory(k, b) if r)
                self.assertEqual(trajectory_drift(k, b), direct)
        for row in exact_rows():
            if row['k'] <= 9:
                k = row['k']
                self.assertEqual(row['sum_drift'],
                                 sum(trajectory_drift(k, b) for b in range(1, 1 << k, 2)))

    def test_profile_against_literal_subsets(self):
        for odd_only in (False, True):
            profile = drift_profile(4, odd_only=odd_only, exact=True)
            for d in range(1, 5):
                direct = Fraction()
                for q, previous, initial_v in prefixes(d):
                    if odd_only:
                        if initial_v:
                            continue
                        weight = Fraction(1, q*(q+1)*prod(previous))
                    else:
                        weight = Fraction(1, (1 << (initial_v+1))*q*(q+1)*prod(previous))
                    direct += (1-v2(q))*weight
                self.assertEqual(profile[d], direct)

    def test_positive_constant_series(self):
        for n, expected in ((1, 1-log(2)), (2, 1-pi/4)):
            lower = float(euler_integral(n, 40))
            self.assertLessEqual(lower, expected+1e-15)
            self.assertLessEqual(expected, lower+2**-40/(n+1)+1e-15)
        root = Path(__file__).resolve().parents[1]/'data'
        saved = json.loads((root/'valuation_drift_constant.json').read_text())
        self.assertEqual(saved, constant_certificate())
        self.assertEqual(saved['lower_numerator'], 812426711415)
        self.assertEqual(saved['upper_numerator'], 812426711416)


if __name__ == '__main__':
    unittest.main()
