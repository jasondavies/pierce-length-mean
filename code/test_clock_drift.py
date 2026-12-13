from fractions import Fraction
import csv
from pathlib import Path
from math import lcm
import unittest

from band_sample import band_count
from clock_drift import band_count_drift, clock_moments
from test_occupation import selected_set_interval
from valuation_drift import drift_profile


class ClockDrift(unittest.TestCase):
    def test_prefix_counterexample_and_periodic_obstruction(self):
        def moments(k, limit):
            count = steps = square = 0
            for start in range(1, limit+1, 2):
                b = start
                drift = 0
                while b:
                    # Modular exponentiation avoids constructing 2**k when k is huge.
                    r = pow(2, k, b)
                    if r:
                        gain = (r & -r).bit_length()-(b & -b).bit_length()
                        drift += 1-gain
                        steps += 1
                    b = r
                count += 1
                square += drift*drift
            return count, steps, square
        self.assertEqual(moments(12, 121), (61, 121, 253))
        for j in range(2, 5):
            small = 1 << j
            limit = small*small+1
            period = 1
            for m in range(3, limit+1, 2):
                residue = 2 % m
                order = 1
                while residue != 1:
                    residue = 2*residue % m
                    order += 1
                period = lcm(period, order)
            k = j+period
            self.assertGreater(k, limit.bit_length())
            count, steps, square = moments(k, limit)
            self.assertLessEqual(steps, 2*count)
            self.assertGreaterEqual(square, (count-small//2)*(j-1)**2)

    def test_saved_full_moments_by_literal_paths(self):
        root = Path(__file__).resolve().parents[1]/'data'
        with (root/'full_drift_square.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([(int(r['k']), r['law']) for r in rows],
                         [(k, law) for k in range(1, 26) for law in ('full', 'odd')])
        with (root/'exact.csv').open() as stream:
            existing = {int(r['k']): r for r in csv.DictReader(stream)}
        with (root/'valuation_drift_exact.csv').open() as stream:
            old_drift = {int(r['k']): int(r['sum_drift']) for r in csv.DictReader(stream)}
        for row in rows:
            k = int(row['k'])
            odd = row['law'] == 'odd'
            values = [int(row[name]) for name in
                      ('count', 'length_sum', 'drift_sum', 'drift_square_sum')]
            count, lengths, total, square = values
            self.assertEqual(lengths, int(existing[k]['odd_total' if odd else 'total']))
            if odd:
                self.assertEqual(total, old_drift[k])
            self.assertEqual(int(row['square_minus_twice_steps']), square-2*(lengths-count))
            self.assertLessEqual(square-2*(lengths-count), 0)  # finite data only
            if k <= 10:
                direct = [0]*4
                n = 1 << k
                for start in range(1, n+1, 2 if odd else 1):
                    b = start
                    length = drift = 0
                    while b:
                        q, b = divmod(n, b)
                        length += 1
                        if b:
                            drift += 1-((q & -q).bit_length()-1)
                    for j, value in enumerate((1, length, drift, drift*drift)):
                        direct[j] += value
                self.assertEqual(values, direct)

    def test_moments_against_literal_continuous_cylinders(self):
        for distance in range(1, 4):
            cutoff = (1 << distance)-1
            for odd in (False, True):
                totals = [Fraction() for _ in range(3)]
                for mask in range(1 << cutoff):
                    selected = [q for q in range(1, cutoff+1) if mask >> (q-1) & 1]
                    low, high = selected_set_interval(selected, cutoff)
                    for initial in ([0] if odd else range(distance)):
                        weight = high-low
                        if not odd:
                            weight /= 1 << (initial+1)
                        clock = initial
                        count = drift = 0
                        for q in selected:
                            valuation = (q & -q).bit_length()-1
                            if q.bit_length()+clock <= distance:
                                count += 1
                                drift += 1-valuation
                            clock += valuation
                        for j, value in enumerate((count, drift, drift*drift)):
                            totals[j] += weight*value
                observed = list(clock_moments(distance, odd_only=odd, exact=True))[-1]
                self.assertEqual(tuple(totals), observed[1:])

    def test_first_moment_against_existing_profile(self):
        for odd in (False, True):
            profile = drift_profile(7, odd_only=odd, exact=True)
            exact = list(clock_moments(7, odd_only=odd, exact=True))
            approx = list(clock_moments(7, odd_only=odd))
            for d in range(8):
                self.assertEqual(exact[d][2], sum(profile[:d+1]))
                for a, b in zip(exact[d], approx[d]):
                    self.assertAlmostEqual(float(a), b, places=12)

    def test_predictable_stopping_martingale_identity(self):
        distance = 3
        cutoff = (1 << distance)-1
        for odd in (False, True):
            expected_centered = expected_square = expected_bracket = Fraction()
            for mask in range(1 << cutoff):
                selected = [q for q in range(1, cutoff+1) if mask >> (q-1) & 1]
                low, high = selected_set_interval(selected, cutoff)
                for initial in ([0] if odd else range(distance)):
                    weight = (high-low)/(1 if odd else 1 << (initial+1))
                    clock = initial
                    centered = bracket = Fraction()
                    for q in range(1, cutoff+1):
                        valuation = (q & -q).bit_length()-1
                        chosen = int(q in selected)
                        p = Fraction(1, q+1)
                        if q.bit_length()+clock <= distance:
                            centered += (1-valuation)*(chosen-p)
                            bracket += (1-valuation)**2*p*(1-p)
                        clock += chosen*valuation
                    expected_centered += weight*centered
                    expected_square += weight*centered**2
                    expected_bracket += weight*bracket
            self.assertEqual(expected_centered, 0)
            self.assertEqual(expected_square, expected_bracket)

    def test_actual_drift_against_full_forward_paths_and_odd_parts(self):
        for k in range(1, 10):
            n = 1 << k
            for start in range(1, n+1):
                for distance in range(k):
                    b = start
                    count = drift = 0
                    while b:
                        q, remainder = divmod(n, b)
                        odd = b//(b & -b)
                        if odd > 1 and k+1-odd.bit_length() <= distance:
                            count += 1
                            drift += 1-((q & -q).bit_length()-1)
                        b = remainder
                    self.assertEqual(band_count_drift(k, start, distance), (count, drift))
                    self.assertEqual(band_count(k, start, distance), count)


if __name__ == '__main__':
    unittest.main()
