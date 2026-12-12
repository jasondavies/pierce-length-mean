from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
import random
import unittest

from reverse_coding import prefix, primes_below
from tuned import c_bounds, c_simple, common_suffix, ordered_count, report, stopped_real
from tuned_samples import path, sample, tuned
from windows import subsets

DATA = Path(__file__).resolve().parents[1] / "data"


def global_stops(word, edges, need, cap, digit_cap):
    count = cells = 0
    ends = []
    for a, b in zip(edges, edges[1:]):
        cells += 1
        count += sum(a <= v < b for v in word)
        if cells > cap or count > digit_cap:
            return None
        if count >= need or b == edges[-1]:
            ends.append(b)
            cells = count = 0
    return tuple(ends)


class TunedTests(unittest.TestCase):
    def test_stopping(self):
        for need, cap, digit_cap in ((1, 2, 2), (2, 3, 4), (3, 4, 5), (1, 5, 8)):
            n = 72
            edges = (1, 3, 5, 7, 10)
            full = Counter()
            for w in subsets(1, 10):
                ends = global_stops(w, edges, need, cap, digit_cap)
                if ends is None:
                    continue
                full[len(w), gcd(n, prod(w)), ends] += Q(1, 10*prod(w))
            self.assertEqual(full, stopped_real(n, edges, need, cap, digit_cap))

    def test_suffix(self):
        edges = (1, 3, 6, 10, 13)
        for n, reserve in ((48, 2), (36, 6), (420, 1), (945, 3)):
            out = Counter()
            for choices in product(*([None, *range(i, j)] for i, j in zip(edges, edges[1:]))):
                word = tuple(a for a in choices if a)
                t = gcd(n, prod(word))
                if n // t % reserve:
                    continue
                # The left-boundary factors telescope in the suffix weight.
                first = next((edges[i] for i, a in enumerate(choices) if a), edges[-1])
                out[len(word), t] += Q(first**2, prod(word)*edges[-1]**2)
            self.assertEqual(common_suffix(n, edges, reserve), out)
            for k in range(5):
                self.assertLessEqual(sum(w for (i, _), w in out.items() if i == k), Q(1, 2**k))

    def test_ordered_factorizations(self):
        last = [int(i == 1) for i in range(71)]
        for k in range(6):
            self.assertEqual([ordered_count(i, k) for i in range(1, 71)], last[1:])
            last = [sum(last[i//d] for d in range(1, i+1) if i % d == 0) for i in range(71)]

    def test_model_constant(self):
        self.assertLess(c_simple(), Q(29, 50))
        coarse = c_bounds(32, 4, 64)
        fine = c_bounds(64, 16, 80)
        self.assertLess(coarse[0], fine[0])
        self.assertLess(fine[1], coarse[1])
        self.assertLess(Q(76, 100), fine[0])
        self.assertLess(fine[1], Q(77, 100))

    def test_denominators(self):
        self.assertEqual(tuned(100) % 41**2, 0)
        self.assertNotEqual(tuned(100) % 41**3, 0)
        for y in (3, 10, 30, 100, 300, 1000):
            n = tuned(y)
            self.assertEqual(n, prod(p ** max(1, round(y/(p-1))) for p in primes_below(y+1)))

    def test_count_samples(self):
        rng = random.Random(42)
        for y in (5, 11, 20):
            n = tuned(y)
            for m in [1, n, *[rng.randrange(1, n+1) for _ in range(30)]]:
                for k in (1, 2, 5, 10, 100):
                    self.assertEqual(path(n, m, k),
                                     (len(prefix(n, m, 1 << k)[0]), len(prefix(n, m, n+1)[0])))

    def test_saved_data(self):
        self.assertEqual(report(), json.loads((DATA / 'tuned.json').read_text()))
        rows = json.loads((DATA / 'tuned_samples.json').read_text())
        self.assertEqual(rows[0], sample(100, rows[0]['samples'], rows[0]['seed']))
        for row in rows:
            self.assertLessEqual(row["before"], row["sum_length"])
            self.assertGreaterEqual(row["sum_squares"] * row["samples"], row["sum_length"]**2)
            self.assertEqual(round(row["sum_length"] / row["samples"], 7), row["mean"])


if __name__ == "__main__":
    unittest.main()
