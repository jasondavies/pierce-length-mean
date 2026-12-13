import json
from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod
from pathlib import Path
from random import Random
import unittest

from gain_counts import actual, collect, omega, reduced, stats, summary
from reverse_coding import primes_below
from tuned_samples import tuned
from windows import subsets

DATA = Path(__file__).resolve().parents[1] / "data"


class GainTests(unittest.TestCase):
    def test_split(self):
        primes = primes_below(90)
        for n in range(1, 90):
            for m in range(1, n+1):
                word = actual(n, m)
                self.assertEqual(word, reduced(n, m))
                for cutoff in (1, 2, 3, 5, 9, n+1):
                    out = stats(n, m, cutoff, primes)
                    early = [(a, h) for a, h in word if a < cutoff]
                    tail = word[len(early):]
                    self.assertEqual(out['initial'], summary(early))
                    self.assertEqual(out['tail'], summary(tail))
                    self.assertEqual(out['total'], summary(word))
                    self.assertEqual(out['left'], omega(n//gcd(n, m*prod(a for a, h in early)), primes))
                    self.assertLessEqual(out['tail']['changes'], out['left'])
                    left_runs = ''.join('0' if h == 1 else '1' for a, h in early).split('1')
                    self.assertEqual(out['initial']['longest'], max(map(len, left_runs)))
                    self.assertEqual(out['initial']['runs'], sum(1 for i in left_runs if i))

    def test_marked_lists(self):
        for n in (30, 72, 108, 210, 2520):
            start, stop = 1, 10
            full = Counter()
            for w in subsets(start, stop):
                g = 1
                labels = ()
                for a in w:
                    h = gcd(a, n//g)
                    g *= h
                    labels += (h == 1,)
                full[g, labels] += Q(start, stop*prod(w))
            # Compute the same joint law by independent selections.
            out = Counter({(1, ()): Q(1)})
            for a in range(start, stop):
                step = Counter()
                for (r, seq), p in out.items():
                    h = gcd(n//r, a)
                    step[r, seq] += p * Q(a, a+1)
                    step[r*h, seq+(h == 1,)] += p / (a+1)
                out = step
            self.assertEqual(out, full)

    def test_physical_envelope(self):
        for n, z in ((60, 3), (360, 5), (756, 2), (1008, 3), (8064, 7)):
            P = prod(primes_below(z+1))
            for m in range(1, n+1):
                g = 1
                for a, h in actual(n, m):
                    self.assertEqual(g, gcd(n, g))
                    route_h = gcd(a, n//g)
                    self.assertEqual(route_h % h, 0)
                    if n//gcd(m*g, n) % P == 0:
                        self.assertLessEqual(gcd(a, n) == 1, route_h == 1)
                        self.assertLessEqual(route_h == 1, h == 1)
                        self.assertLessEqual(h == 1, gcd(route_h, P) == 1)
                        self.assertEqual(gcd(a, P), gcd(route_h, P))
                    g *= route_h

    def test_examples(self):
        rows = json.loads((DATA/'gain_counts.json').read_text())
        samples = json.loads((DATA/'tuned_samples.json').read_text())
        for row in rows:
            y = row['y']
            if y <= 6:
                self.assertEqual({'seed': None, **collect(y, range(1, tuned(y)+1),
                                                        row['cutoff_bits'])}, row)
            self.assertLessEqual(row['sums']['tail']['changes'], row['left'])
            for part in row['sums']:
                sums = row['sums'][part]
                self.assertEqual(sums['changes']+sums['unchanged'], sums['count'])
                self.assertEqual(sum(row['longest'][part].values()), row['samples'])
                self.assertEqual(sum(int(i)*v for i, v in row['longest'][part].items()),
                                 sums['longest'])
        for row, s in zip(rows[-len(samples):], samples):
            for key in ('y', 'samples', 'seed', 'cutoff_bits'):
                self.assertEqual(s[key], row[key])
            self.assertEqual(s['sum_length'], row['sums']['total']['count'])
            self.assertEqual(s['before'], row['sums']['initial']['count'])

    def test_large_arithmetic(self):
        rng = Random(8083)
        for y in (7, 15, 100, 300):
            n = tuned(y)
            for m in [1, n, *[rng.randrange(1, n+1) for _ in range(10)]]:
                self.assertEqual(actual(n, m), reduced(n, m))


if __name__ == '__main__':
    unittest.main()
