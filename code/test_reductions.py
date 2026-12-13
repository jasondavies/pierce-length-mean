"""Independent exact checks of the mathematical reductions and counterexamples."""
from fractions import Fraction
from math import isqrt
from collections import defaultdict
from pathlib import Path
import csv
import unittest
from dyadic import length, trajectory, reduced_step, predecessors, v2
from short_counts import short_counts


def real_length(x):
    count = 0
    while x:
        q = x.denominator // x.numerator
        x = 1 - q*x
        count += 1
    return count


def general_lengths(n):
    d = [0]*(n+1)
    for m in range(1, n+1):
        d[m] = 1 + d[n % m]
    return d


class Reductions(unittest.TestCase):
    def test_fraction_algorithm_and_exact_budget(self):
        for k in range(1, 11):
            for b in range(1, (1 << k)+1):
                steps = list(trajectory(k, b))
                self.assertEqual(len(steps), real_length(Fraction(b, 1 << k)))
                budget = Fraction(1)
                for m, q, r, mu, v in steps[:-1]:
                    self.assertEqual(v2(r), v2(m)+v)
                    budget *= Fraction(m, r) * (1 << v)
                self.assertEqual(budget, b >> v2(b))

    def test_odd_decomposition(self):
        previous = 1
        for k in range(1, 13):
            values = general_lengths(1 << k)
            self.assertEqual(sum(values), previous + sum(values[1::2]))
            previous = sum(values)

    def test_inverse_graph(self):
        max_k = 9
        actual = defaultdict(list)
        for k in range(1, max_k+1):
            for mu in range(3, 1 << k, 2):
                actual[reduced_step(k, mu)].append((k, mu))
        for k in range(1, max_k+1):
            for mu in range(1, 1 << k, 2):
                self.assertEqual(predecessors(k, mu, max_k), sorted(actual[k, mu]))

    def test_doubling_identities(self):
        for n in range(1, 501):
            a = general_lengths(n)
            b = general_lengths(2*n)
            self.assertEqual(sum(b), 2*sum(b[1:n+1])+n-1)
            for m in range(1, n+1):
                r = n % m
                diff = b[m]-a[m]
                if 2*r < m:
                    self.assertEqual(diff, 0)
                else:
                    s = 2*r-m
                    self.assertEqual(diff, b[s]-a[r])

    def test_shortcut_counterexamples(self):
        self.assertEqual(length(29, 390601287), 31)
        self.assertEqual(length(16, 29), 6)
        self.assertEqual(general_lengths(34)[9], 5)
        self.assertEqual(general_lengths(17)[9], 3)
        self.assertEqual(sum(general_lengths(80)[1:8])-
                         sum(general_lengths(40)[1:8]), 1)
        self.assertEqual(sum(x >= 5 for x in general_lengths(128)[1:65]), 3)
        self.assertEqual(sum(x >= 5 for x in general_lengths(64)[1:]), 2)
        self.assertEqual(sum(general_lengths(16)), 31)
        self.assertEqual(sum(general_lengths(1 << 16)[1:17]), 32)

    def test_mersenne_numerators_and_first_three_caps(self):
        for k in range(2, 129):
            for a in range(2, k+1):
                self.assertEqual(length(k, (1 << a)-1), 2)
        for k in range(1, 15):
            n = 1 << k
            a = general_lengths(n)
            b = general_lengths(2*n)
            odd_twos = sum(x == 2 for x in b[1::2])
            self.assertGreaterEqual(odd_twos, k)
            h_twos = sum(x == 2 for x in b[1:n+1])
            s_twos = sum(x == 2 for x in a[1:])
            self.assertEqual(h_twos-s_twos, odd_twos-k)
            for cap in range(1, 4):
                self.assertLessEqual(sum(min(x, cap) for x in b[1:n+1]),
                                     sum(min(x, cap) for x in a[1:]))

    def test_capped_histogram_identity(self):
        # Verify the C checker's cumulative-count formula independently against
        # directly capped lengths. This is a finite check, not the conjecture.
        for n in range(1, 301):
            a = general_lengths(n)[1:]
            b = general_lengths(2*n)[1:n+1]
            for cap in range(1, max(a+b)+2):
                direct = sum(min(x, cap) for x in b)-sum(min(x, cap) for x in a)
                counted = sum(sum(x <= j for x in a)-sum(x <= j for x in b)
                              for j in range(1, cap))
                self.assertEqual(direct, counted)

    def test_binary_repunit_family(self):
        def tau(n):
            return sum(2-(d*d == n) for d in range(1, isqrt(n)+1) if n % d == 0)
        for k in range(2, 80):
            numerators = []
            predicted = 0
            for a in range(1, k//2+1):
                u = k//a
                predicted += u-1-(tau(u+1)-2 if k % a else 0)
                for r in range(2, u+1):
                    if k % (a*r) <= (r-1)*a:
                        b = sum(1 << (a*j) for j in range(r))
                        self.assertEqual(length(k, b), 2)
                        numerators.append(b)
            self.assertEqual(len(numerators), predicted)
            self.assertEqual(len(set(numerators)), predicted)

    def test_committed_exact_data(self):
        path = Path(__file__).resolve().parents[1] / "data" / "exact.csv"
        with path.open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([int(r["k"]) for r in rows], list(range(1, 32)))
        previous_total = 1
        for row in rows:
            k = int(row["k"])
            self.assertEqual(int(row["odd_total"]), int(row["total"])-previous_total)
            previous_total = int(row["total"])
            self.assertEqual(length(k, int(row["argmax"])), int(row["max_length"]))
            if k <= 16:
                values = general_lengths(1 << k)
                self.assertEqual(sum(values), int(row["total"]))
                self.assertEqual(sum(values[1::2]), int(row["odd_total"]))
                self.assertEqual(max(values), int(row["max_length"]))

    def test_sparse_short_counts(self):
        def trial_divisors(n):
            ds = set()
            for d in range(1, isqrt(n)+1):
                if n % d == 0:
                    ds.update((d, n//d))
            return sorted(ds)
        second, third = short_counts(16, divisors=trial_divisors)
        for k in range(1, 17):
            forward = general_lengths(1 << k)
            self.assertEqual(second[k], {b for b in range(1, 1 << k, 2)
                                         if forward[b] == 2})
            self.assertEqual(third[k], sum(forward[b] == 3
                                          for b in range(1, 1 << k, 2)))

    def test_committed_short_counts(self):
        path = Path(__file__).resolve().parents[1] / "data" / "short_counts.csv"
        with path.open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([int(r["k"]) for r in rows], list(range(1, 65)))
        old_second = 0
        for row in rows:
            k, o2, o3 = (int(row[f]) for f in ("k", "odd_length2", "odd_length3"))
            self.assertEqual(old_second, int(row["total_length2_previous"]))
            margin = o2+o3-old_second-(k-1)
            self.assertEqual(margin, int(row["cap4_margin"]))
            if k <= 18:
                forward = general_lengths(1 << k)
                previous = general_lengths(1 << (k-1))
                self.assertEqual(o2, sum(x == 2 for x in forward[1::2]))
                self.assertEqual(o3, sum(x == 3 for x in forward[1::2]))
                direct = sum(min(x, 4) for x in forward[1:(1 << (k-1))+1])
                direct -= sum(min(x, 4) for x in previous[1:])
                self.assertEqual(direct, -margin)
            old_second += o2


if __name__ == "__main__":
    unittest.main()
