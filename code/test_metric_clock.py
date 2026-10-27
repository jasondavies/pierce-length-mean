"""Exact checks for the continuous clock and the failed stochastic ordering."""
import csv
from fractions import Fraction
from math import factorial, isqrt, prod
import json
from pathlib import Path
import unittest

from clock_moments import clock_moments
from dyadic import v2
from metric_clock import clock_law, stochastic_counterexample
from occupation_limit import limiting_profile
from test_occupation import prefixes, selected_set_interval


class MetricClock(unittest.TestCase):
    def test_large_divisor_short_trajectory_construction(self):
        def divisors(n):
            result = set()
            for d in range(1, isqrt(n)+1):
                if n % d == 0:
                    result.update((d, n//d))
            return sorted(result)
        for m in (3, 5, 7):
            for k in range(3*m, 25):
                t = (k//(3*m)).bit_length()-1
                a = m << t
                h = a*(k//a)
                self.assertLess(2*k, 3*h)
                self.assertLessEqual(h, k)
                mersenne = (1 << h)-1
                ds = divisors(mersenne)
                large = [mu for mu in ds if mu*mu > mersenne]
                self.assertEqual(2*len(large), len(ds))
                self.assertGreaterEqual(Fraction(len(large)), Fraction(k, 3*m)**len(divisors(m))/8)
                for mu in large:
                    self.assertEqual((1 << k) % mu, 1 << (k-h))
                    self.assertEqual((1 << k) % ((1 << k) % mu), 0)

    def test_ordered_clock_coordinate_tail_bound(self):
        laws = [clock_law(d, exact=True) for d in range(7)]
        for d in range(1, 7):
            for r in range(6):
                h = sum(laws[d-1][:r+1])-sum(laws[d][:r+1])
                self.assertGreaterEqual(h, 0)
                self.assertLessEqual(h, Fraction((d+1)**(2*r+1), (1 << d)*factorial(r)))
                if d <= 3:
                    direct = sum((Fraction(1, (1 << (v+1))*q*(q+1)*prod(previous))
                                  for q, previous, v in prefixes(d) if len(previous) == r), Fraction(0))
                    self.assertEqual(h, direct)

    def test_prefix_derivative_moments_against_full_law(self):
        exact = clock_moments(6, exact=True)
        approximate = clock_moments(6)
        for d in range(7):
            law = clock_law(d, exact=True)
            mean = sum(i*p for i, p in enumerate(law))
            var = sum((i-mean)**2*p for i, p in enumerate(law))
            third = sum((i-mean)**3*p for i, p in enumerate(law))
            self.assertEqual(exact[d], (mean, var, third))
            for x, y in zip(exact[d], approximate[d]):
                self.assertAlmostEqual(float(x), y, places=12)

    def test_exact_mass_mean_and_empty_clock(self):
        profile = limiting_profile(5, exact=True)
        for d in range(6):
            law = clock_law(d, exact=True)
            self.assertEqual(sum(law), 1)
            self.assertEqual(sum(count*weight for count, weight in enumerate(law)), sum(profile[1:d+1]))
            self.assertEqual(law[0], Fraction(d+2, 1 << (d+1)))
            for cap in (1, 2, 3):
                expected = [Fraction(0)]*(cap+1)
                for count, weight in enumerate(law):
                    expected[min(count, cap)] += weight
                observed = clock_law(d, exact=True, cap=cap)
                observed += [Fraction(0)]*(len(expected)-len(observed))
                self.assertEqual(observed, expected)

    def test_against_literal_pattern_intervals(self):
        for d in range(1, 4):
            cutoff = (1 << d)-1
            direct = [Fraction(0)]*(cutoff+1)
            direct[0] = Fraction(1, 1 << d)
            for mask in range(1 << cutoff):
                selected = [q for q in range(1, cutoff+1) if mask & (1 << (q-1))]
                lo, hi = selected_set_interval(selected, cutoff)
                for v in range(d):
                    accumulated, count = v, 0
                    for q in selected:
                        count += q.bit_length()+accumulated <= d
                        accumulated += v2(q)
                    direct[count] += (hi-lo)/Fraction(1 << (v+1))
            law = clock_law(d, exact=True)
            law += [Fraction(0)]*(len(direct)-len(law))
            self.assertEqual(law, direct)

    def test_stochastic_counterexample_certificate(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/metric_clock_counterexample.json').read_text())
        actual = json.loads(json.dumps(stochastic_counterexample()))
        self.assertEqual(saved, actual)
        grid = Fraction(**actual['grid_cdf'])
        metric = Fraction(**actual['metric_cdf'])
        self.assertEqual(grid, Fraction(127, 128))
        self.assertGreater(metric, Fraction(397, 400))
        self.assertGreater(metric, grid)
        conditioned = actual['odd_conditioning_counterexample']
        odd_grid = Fraction(**conditioned['grid_odd_capped_mean'])
        odd_metric = Fraction(**conditioned['metric_given_V_zero_capped_mean'])
        self.assertEqual(odd_grid, Fraction(59, 32))
        self.assertLess(odd_metric, Fraction(18431, 10000))
        self.assertGreater(odd_grid, odd_metric)

    def test_committed_comparison_data(self):
        root = Path(__file__).resolve().parents[1]
        with (root/'data/exact.csv').open() as stream:
            totals = {int(row['k']): int(row['total']) for row in csv.DictReader(stream)}
        with (root/'data/clock_comparison.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([int(row['k']) for row in rows], list(range(2, 26)))
        for row in rows:
            k = int(row['k'])
            self.assertAlmostEqual(float(row['grid_nonterminal_mean']), totals[k]/(1 << k)-1, places=12)
            self.assertAlmostEqual(float(row['model_mass']), 1.0, places=11)
            # This only checks the reported finite floating-point evidence.
            self.assertGreaterEqual(float(row['capped_min_difference_after_one']), -1e-12)
            if k <= 7:
                law = clock_law(k-1, exact=True)
                cap = int(row['maximum_nonterminal'])
                expected = sum(min(count, cap)*weight for count, weight in enumerate(law))
                self.assertAlmostEqual(float(row['model_mean_capped_at_grid_max']), float(expected), places=12)


if __name__ == '__main__':
    unittest.main()
