"""Independent exact checks of the mathematical reductions and counterexamples."""
from fractions import Fraction
from collections import defaultdict
from pathlib import Path
import csv
import unittest
from dyadic import length, trajectory, reduced_step, predecessors, v2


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

    def test_committed_exact_data(self):
        path = Path(__file__).resolve().parents[1] / "data" / "exact.csv"
        with path.open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([int(r["k"]) for r in rows], list(range(1, 30)))
        for row in rows:
            k = int(row["k"])
            self.assertEqual(length(k, int(row["argmax"])), int(row["max_length"]))
            if k <= 16:
                values = general_lengths(1 << k)
                self.assertEqual(sum(values), int(row["total"]))
                self.assertEqual(sum(values[1::2]), int(row["odd_total"]))
                self.assertEqual(max(values), int(row["max_length"]))


if __name__ == "__main__":
    unittest.main()
