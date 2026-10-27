"""Independent checks of occupation counts and the finite-prefix formula."""
import csv
from fractions import Fraction
from math import prod
from pathlib import Path
import unittest

from dyadic import trajectory, v2
from occupation_limit import limiting_profile


def prefixes(distance):
    for q in range(1, 1 << distance):
        for mask in range(1 << (q-1)):
            preceding = [a for a in range(1, q) if mask & (1 << (a-1))]
            initial_v = distance-q.bit_length()-sum(v2(a) for a in preceding)
            if initial_v >= 0:
                yield q, preceding, initial_v


def prefix_grid_count(k, distance):
    result = 0
    for q, preceding, initial_v in prefixes(distance):
        lo, hi = Fraction(1, q+1), Fraction(1, q)
        for a in reversed(preceding):
            lo, hi = (1-hi)/a, (1-lo)/a
        grid = 1 << (k-initial_v)
        lo, hi = lo*grid, hi*grid
        lower = lo.numerator//lo.denominator
        upper = (hi.numerator+hi.denominator-1)//hi.denominator-1
        result += (upper+1)//2-(lower+1)//2
    return result


class Occupation(unittest.TestCase):
    def test_profile_against_literal_subsets(self):
        exact = limiting_profile(5, exact=True)
        self.assertEqual(exact[1:4], [Fraction(1, 4), Fraction(3, 8), Fraction(293, 720)])
        for distance in range(1, 5):
            direct = sum((Fraction(1, (1 << (v+1))*q*(q+1)*prod(previous))
                          for q, previous, v in prefixes(distance)), Fraction(0))
            self.assertEqual(exact[distance], direct)
        approximate = limiting_profile(5)
        for x, y in zip(exact, approximate):
            self.assertAlmostEqual(float(x), y, places=14)

    def test_finite_prefix_grid_formula(self):
        for k in range(2, 11):
            counts = [0]*k
            for b in range(1, (1 << k)+1):
                for _, _, r, mu, _ in trajectory(k, b):
                    if r:
                        counts[k-(mu.bit_length()-1)] += 1
            for distance in range(1, min(3, k-1)+1):
                self.assertEqual(prefix_grid_count(k, distance), counts[distance])

    def test_exact_occupation_data(self):
        root = Path(__file__).resolve().parents[1]
        with (root/"data/occupation.csv").open() as stream:
            rows = list(csv.DictReader(stream))
        with (root/"data/exact.csv").open() as stream:
            totals = {int(r["k"]): int(r["total"]) for r in csv.DictReader(stream)}
        grouped = {}
        for row in rows:
            k, d, j, visits = (int(row[f]) for f in ("k", "distance", "shell", "visits"))
            self.assertEqual(j, k-d)
            self.assertEqual(1 <= d < k, True)
            grouped.setdefault(k, {})[d] = visits
            self.assertAlmostEqual(visits/(1 << k), float(row["mean_visits"]), places=11)
        self.assertEqual(sorted(grouped), list(range(2, 28)))
        for k, values in grouped.items():
            self.assertEqual(sorted(values), list(range(1, k)))
            self.assertEqual(sum(values.values()), totals[k]-(1 << k))
            if k <= 11:
                direct = [0]*k
                for b in range(1, (1 << k)+1):
                    for _, _, r, mu, _ in trajectory(k, b):
                        if r:
                            direct[k-(mu.bit_length()-1)] += 1
                self.assertEqual([values[d] for d in range(1, k)], direct[1:])


if __name__ == "__main__":
    unittest.main()
