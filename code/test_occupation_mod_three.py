from collections import Counter
import csv
from fractions import Fraction
from math import prod
from pathlib import Path
import unittest

from dyadic import trajectory, v2
from occupation_mod_three import marked_profile
from test_occupation import prefixes, selected_digits, selected_set_interval


class MarkedOccupation(unittest.TestCase):
    def test_profile_against_literal_subsets_and_residues(self):
        exact = marked_profile(4, exact=True)
        self.assertEqual(exact[1:3], [Fraction(1, 12), Fraction(1, 8)])
        for d in range(1, 5):
            direct = Fraction(0)
            for q, previous, initial_v in prefixes(d):
                hit = 0
                for initial_r in range(3):
                    r = initial_r
                    for a in previous:
                        r = (1-a*r) % 3
                    hit += r == 0
                direct += Fraction(hit, 3*(1 << (initial_v+1))*q*(q+1)*prod(previous))
            self.assertEqual(exact[d], direct)
        for x, y in zip(exact, marked_profile(4)):
            self.assertAlmostEqual(float(x), y, places=14)

    def test_marked_selected_cost_matches_forward_visits(self):
        for k in range(2, 9):
            n = 1 << k
            for distance in range(1, min(5, k-1)+1):
                for b in range(1, n+1):
                    expected = [0]*(distance+1)
                    for _, _, remainder, mu, _ in trajectory(k, b):
                        d = k-(mu.bit_length()-1)
                        if remainder and mu % 3 == 0 and d <= distance:
                            expected[d] += 1
                    observed = [0]*(distance+1)
                    r = b*pow(n, -1, 3) % 3
                    accumulated_v = v2(b)
                    for q in selected_digits(b, n, 1 << distance):
                        d = q.bit_length()+accumulated_v
                        if d <= distance and r == 0:
                            observed[d] += 1
                        accumulated_v += v2(q)
                        r = (1-q*r) % 3
                    self.assertEqual(observed, expected)

    def test_joint_residue_grid_mass_bound(self):
        for cutoff in range(1, 7):
            widths = []
            for mask in range(1 << cutoff):
                selected = [a for a in range(1, cutoff+1) if mask & (1 << (a-1))]
                lo, hi = selected_set_interval(selected, cutoff)
                widths.append(hi-lo)
            for k in range(2, 8):
                n = 1 << k
                counts = Counter()
                for b in range(1, n):
                    selected = selected_digits(b, n, cutoff)
                    mask = sum(1 << (a-1) for a in selected)
                    counts[v2(b), mask, b*pow(n, -1, 3) % 3] += 1
                for v in range(k):
                    for mask, width in enumerate(widths):
                        expected = Fraction(n, 3*(1 << (v+1)))*width
                        for r in range(3):
                            self.assertLessEqual(abs(counts[v, mask, r]-expected), 2)

    def test_saved_exact_marked_counts(self):
        root = Path(__file__).resolve().parents[1]/'data'
        with (root/'occupation.csv').open() as stream:
            old = {(int(r['k']), int(r['distance'])): int(r['visits'])
                   for r in csv.DictReader(stream)}
        with (root/'occupation_mod_three.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual(len(rows), len(old))
        direct = {}
        for k in range(2, 10):
            counts = [0]*k
            for b in range(1, (1 << k)+1):
                for _, _, remainder, mu, _ in trajectory(k, b):
                    if remainder and mu % 3 == 0:
                        counts[k-(mu.bit_length()-1)] += 1
            direct[k] = counts
        for row in rows:
            k, d = int(row['k']), int(row['distance'])
            visits, marked = int(row['visits']), int(row['divisible_visits'])
            self.assertEqual(visits, old[k, d])
            self.assertLessEqual(marked, visits)
            self.assertAlmostEqual(marked/(1 << k), float(row['mean_divisible_visits']),
                                   places=11)
            if k in direct:
                self.assertEqual(marked, direct[k][d])


if __name__ == '__main__':
    unittest.main()
