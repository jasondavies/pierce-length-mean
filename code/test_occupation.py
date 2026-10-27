"""Independent checks of occupation counts and the finite-prefix formula."""
import csv
from fractions import Fraction
from math import prod
from pathlib import Path
import unittest

from band_sample import band_count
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


def selected_digits(numerator, denominator, cutoff):
    """Use integer division, independently of the inverse-cylinder formula."""
    result = []
    while numerator:
        q, numerator = divmod(denominator, numerator)
        if q > cutoff:
            break
        result.append(q)
    return result


def selected_set_interval(selected, cutoff):
    lo, hi = Fraction(0), Fraction(1, cutoff+1)
    for q in reversed(selected):
        lo, hi = (1-hi)/q, (1-lo)/q
    return lo, hi


class Occupation(unittest.TestCase):
    def test_band_count_against_full_trajectories(self):
        for k in range(2, 10):
            for b in range(1, (1 << k)+1):
                visits = [k-(mu.bit_length()-1)
                          for _, _, remainder, mu, _ in trajectory(k, b) if remainder]
                for distance in range(k):
                    self.assertEqual(band_count(k, b, distance),
                                     sum(d <= distance for d in visits))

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

    def test_selected_set_partition_and_grid_discrepancy(self):
        # Includes endpoints where the canonical finite expansion is shorter.
        for cutoff in range(1, 9):
            sets = [[a for a in range(1, cutoff+1) if mask & (1 << (a-1))]
                    for mask in range(1 << cutoff)]
            widths = []
            for selected in sets:
                lo, hi = selected_set_interval(selected, cutoff)
                width = hi-lo
                self.assertEqual(width, Fraction(1, (cutoff+1)*prod(selected)))
                mid = (lo+hi)/2
                self.assertEqual(selected_digits(mid.numerator, mid.denominator, cutoff), selected)
                widths.append(width)
            self.assertEqual(sum(widths), 1)
            for k in range(2, 9):
                n = 1 << k
                counts = {}
                for b in range(1, n):
                    v = v2(b)
                    selected = selected_digits(b, n, cutoff)
                    mask = sum(1 << (a-1) for a in selected)
                    counts[v, mask] = counts.get((v, mask), 0)+1
                for v in range(k):
                    for mask, width in enumerate(widths):
                        main = Fraction(n, 1 << (v+1))*width
                        self.assertLessEqual(abs(counts.get((v, mask), 0)-main), 2)

    def test_selected_set_cost_is_actual_occupation(self):
        for k in range(2, 10):
            n = 1 << k
            for distance in range(1, min(5, k-1)+1):
                for b in range(1, n+1):
                    expected = [0]*(distance+1)
                    for _, _, remainder, mu, _ in trajectory(k, b):
                        if remainder:
                            d = k-(mu.bit_length()-1)
                            if d <= distance:
                                expected[d] += 1
                    observed = [0]*(distance+1)
                    accumulated_v = v2(b)
                    for q in selected_digits(b, n, 1 << distance):
                        d = q.bit_length()+accumulated_v
                        if d <= distance:
                            observed[d] += 1
                        accumulated_v += v2(q)
                    self.assertEqual(observed, expected)

    def test_selected_product_moments(self):
        # Exact enumeration checks the independent-indicator moment formula,
        # including the two different sets with the same empty/digit-one product.
        for cutoff in range(1, 9):
            for t in (1, 2):
                direct = Fraction(0)
                for mask in range(1 << cutoff):
                    selected = [a for a in range(1, cutoff+1) if mask & (1 << (a-1))]
                    p = prod(selected)
                    lo, hi = selected_set_interval(selected, cutoff)
                    direct += p**t*(hi-lo)
                product = prod(Fraction(a+a**t, a+1) for a in range(1, cutoff+1))
                self.assertEqual(direct, product)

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
