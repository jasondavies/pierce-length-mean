from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod
from pathlib import Path
import random
import unittest

from all_primes import (bin_law, blocks, grid_blocks, model_blocks, multiplier,
                        phase, projection, report, units)
from dyadic import v2
from reverse_coding import primes_below
from windows import subsets


def energy(f):
    return sum(abs(y)**2 for y in f.values())


def inner(f, g):
    return sum(f[x].conjugate()*g[x] for x in f)


def vector(m, seed):
    rng = random.Random(seed)
    return {x: complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
            for x in units(m)}


class AllPrimesTests(unittest.TestCase):
    def test_frame(self):
        for m, d in ((1, 1), (9, 3), (15, 15), (45, 15), (105, 35),
                     (225, 15), (315, 105), (675, 15)):
            f = vector(m, 1)
            value = 0
            for r in range(d):
                p = projection(f, m, d, r)
                value += energy(p)
                self.assertLess(abs(inner(f, p)-energy(p)), 1e-9)
                pp = projection(p, m, d, r+d)
                self.assertLess(max(abs(p[x]-pp[x]) for x in p), 1e-9)
            self.assertAlmostEqual(value, energy(f)*d*len(units(m//d))/len(units(m)))

    def test_split_primes_in_projection(self):
        for m, d in ((15, 15), (45, 15), (75, 15), (105, 35), (315, 105)):
            for b in (1, 2, 3, 5, 7, 9, 12, 15, 18, 21, 25, 35, 105):
                g = gcd(b, m)
                l = m//g
                f = vector(l, b)
                d1 = gcd(d, g)
                d2 = d//d1
                for r in (0, 2, 3, 5, 9, 17):
                    if gcd(r-1, d) > 1:
                        continue
                    s = (1-r)*pow(b, -1, d2) % d2
                    observed = projection(multiplier(f, m, b), m, d, r)
                    expected = energy(projection(f, l, d2, s))
                    expected *= len(units(m))/len(units(l))
                    for p in primes_below(d1+1):
                        if d1 % p == 0:
                            expected *= 0 if m % (p*p) == 0 else 1/(p-1)**2
                    self.assertAlmostEqual(energy(observed), expected)

    def test_last_digit_zero_phase(self):
        for d, a, b, D in ((45, 9, 5, 3), (105, 15, 21, 5), (315, 45, 21, 15),
                           (675, 225, 15, 15), (945, 135, 35, 3)):
            ma, mb = d//gcd(a, d), d//gcd(b, d)
            A = multiplier(vector(ma, 7), d, a)
            h = vector(mb, 34)
            B = multiplier(h, d, b)
            Bp = multiplier(projection(h, mb, D, 0), d, b)
            self.assertLess(abs(inner(A, B)-inner(A, Bp)), 1e-9)

    def test_last_digit_rational_phase(self):
        for d, a, b, D in ((105, 3, 6, 35), (225, 5, 10, 15),
                           (315, 9, 18, 35), (945, 27, 54, 35),
                           (2475, 15, 45, 55), (3465, 21, 35, 11)):
            ma, mb = d//gcd(a, d), d//gcd(b, d)
            j = gcd(gcd(a, b), d)
            r = (a//j)*pow(b//j, -1, D) % D
            self.assertEqual(gcd(r-1, D), 1)
            f = vector(ma//D, 123)
            A = {x: phase((a-1)*x, d)*f[x % (ma//D)] for x in units(d)}
            h = vector(mb, 124)
            B = multiplier(h, d, b)
            Bp = multiplier(projection(h, mb, D, r), d, b)
            self.assertLess(abs(inner(A, B)-inner(A, Bp)), 1e-9)

    def test_ordered_law(self):
        boundaries = [3, 5, 8, 11]
        good = set(range(3, 11)) - {6}
        law = bin_law(boundaries, good)
        for m in (9, 15, 25):
            hist = Counter()
            for w in subsets(3, 11):
                if not good.issuperset(w):
                    continue
                if any(sum(lo <= b < hi for b in w) > 1
                       for lo, hi in zip(boundaries, boundaries[1:])):
                    continue
                for x in range(m):
                    y = x
                    for b in w:
                        y = (1-b*y) % m
                    hist[len(w), sum(map(v2, w)), y] += Q(3, 11*prod(w)*m)
            for j in range(5):
                self.assertEqual(law(m, j), {k: v for k, v in hist.items() if k[0] == j})

    def test_block_records(self):
        for w in (1, 2, 3):
            model = Counter()
            for word in subsets(1, 8):
                model[blocks(word, w, 3)] += Q(1, 8*prod(word))
            self.assertEqual(model, model_blocks(w, 3))
            for k in range(4, 11):
                grid = Counter()
                for b in range(1, 1 << k, 2):
                    u = [[0, 0] for _ in range((3+w-1)//w)]
                    while b:
                        q, b = divmod(1 << k, b)
                        if b and q < 8:
                            i = (q.bit_length()-1)//w
                            u[i][0] += 1
                            u[i][1] += v2(q)
                    grid[tuple(map(tuple, u))] += Q(1, 1 << (k-1))
                self.assertEqual(grid, grid_blocks(k, w, 3))

    def test_report(self):
        saved = Path(__file__).resolve().parent.parent / 'data' / 'all_primes.json'
        self.assertEqual(report(), json.loads(saved.read_text()))


if __name__ == '__main__':
    unittest.main()
