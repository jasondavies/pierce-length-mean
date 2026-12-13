from fractions import Fraction
import json
from pathlib import Path
import unittest

from prefix_drift_period import certificate, order_two, rows_from_remainders


def direct(k, cap):
    n = 1 << k
    steps = positive_square = 0
    rows = []
    for start in range(1, cap+1, 2):
        b = start
        drift = 0
        while b:
            q, b = divmod(n, b)
            if b:
                steps += 1
                drift += 1-((q & -q).bit_length()-1)
        positive_square += max(drift, 0)**2
        rows.append((start, steps, positive_square))
    return rows


class PrefixDriftPeriod(unittest.TestCase):
    def test_remainder_recursion_against_literal_trajectories(self):
        for k in range(1, 11):
            cap = min(45, (1 << k)-1)
            remainders = [0]+[(1 << k) % b for b in range(1, cap+1)]
            self.assertEqual(list(rows_from_remainders(remainders, cap)), direct(k, cap))

    def test_complete_small_period_against_literal_trajectories(self):
        cap = 17
        actual = certificate(cap)
        self.assertEqual(actual['exponent_period'], 120)
        maxima = {}
        for k in range(1, cap.bit_length()+120):
            for m, steps, square in direct(k, min(cap, (1 << k)-1)):
                if m == 1:
                    continue
                ratio = Fraction(square, steps)
                if m not in maxima or ratio > maxima[m][0]:
                    maxima[m] = ratio, k, steps, square
        for row in actual['maxima']:
            self.assertEqual(maxima[row['numerator_cap']],
                             (Fraction(row['ratio']), row['exponent'],
                              row['nonterminal_sum'], row['positive_square_sum']))

    def test_saved_period_certificate_and_witnesses(self):
        path = Path(__file__).resolve().parents[1]/'data/prefix_drift_period.json'
        saved = json.loads(path.read_text())
        self.assertEqual(saved, certificate(45))
        self.assertEqual(saved['exponent_period'], 27720)
        self.assertEqual(saved['largest_ratio']['ratio'], '157/53')
        for m in range(3, 46, 2):
            self.assertEqual(pow(2, 27720, m), 1)
        for row in saved['maxima']:
            self.assertEqual(direct(row['exponent'], row['numerator_cap'])[-1],
                             (row['numerator_cap'], row['nonterminal_sum'],
                              row['positive_square_sum']))
        self.assertEqual(direct(66, 45)[-1], (45, 45, 93))
        self.assertEqual(direct(46938, 47)[-1], (47, 57, 178))

    def test_periodicity_of_moments(self):
        for cap in (7, 17, 31):
            row = certificate(cap)
            period = row['exponent_period']
            for k in range(cap.bit_length(), cap.bit_length()+5):
                self.assertEqual(direct(k, cap), direct(k+period, cap))
        self.assertEqual(order_two(1), 1)
        for bad in (0, 2, 4):
            with self.assertRaises(ValueError):
                order_two(bad)


if __name__ == '__main__':
    unittest.main()
