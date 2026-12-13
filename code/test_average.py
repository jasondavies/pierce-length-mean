from itertools import product
import json
from math import gcd
from pathlib import Path
import unittest

from average import band_counts, forward, reconstruct, report, unroll


class AverageTests(unittest.TestCase):
    def test_signed_lattice(self):
        for q, k, l in product(range(1, 9), range(1, 6), range(1, 5)):
            a, b = forward(q, k, l, 1, 0)
            c, d = forward(q, k, l, 0, 1)
            self.assertEqual(abs(a*d-b*c), q*(q+k))
            for y, w in product(range(-7, 8), repeat=2):
                result = reconstruct(q, k, l, y, w)
                divisible = all(t % (a*d-b*c) == 0
                                for t in (d*y-c*w, a*w-b*y))
                self.assertEqual(result is not None, divisible)
                if result:
                    self.assertEqual(forward(q, k, l, *result[:2]), (y, w))
            for n, x in product(range(-8, 9), repeat=2):
                y, w = forward(q, k, l, n, x)
                self.assertEqual(reconstruct(q, k, l, y, w)[:2], (n, x))

    def test_dual_congruence(self):
        for h in range(1, 25):
            for k, f in product(range(1, 13), (-2, 1, 3)):
                freq = {((-r*k) % h, (-r*(k-1)-f*k) % h) for r in range(h)}
                self.assertEqual(len(freq), h)
                self.assertEqual(freq, {(s, t) for s, t in product(range(h), repeat=2)
                                        if (k*(t+f*k)-(k-1)*s) % h == 0})

    def test_run_charging(self):
        for n in range(1, 160):
            for x in range(1, n+1):
                digits, states = unroll(n, x, n)
                self.assertEqual(digits, sorted(set(digits)))
                for a in (1, 2, 4, 8, 16, 32, 64, 128):
                    indices = [i for i, y in enumerate(states[:-1]) if a <= y < 2*a]
                    if not indices:
                        continue
                    primitive = [i for i in indices if gcd(n, states[i]) == 1]
                    for j in range(2, 6):
                        charged = {i for i in indices[-j+1:]}
                        for i in indices:
                            if 2*(states[i]-states[i+1]) > a:
                                charged.update(range(i-j+1, i+1))
                        self.assertLessEqual(len(charged), 4*j+j-1)
                        for i in set(primitive)-charged:
                            self.assertLessEqual(i+j, len(digits))
                            self.assertTrue(all(2*(states[r]-states[r+1]) <= a
                                                for r in range(i, i+j)))

    def test_primitive_bound(self):
        row = band_counts(1, 128, 2)
        total = 0
        for n in range(1, 128):
            total += max(sum(gcd(n, y) == 1 for y in unroll(n, x, n)[1][:-1])
                         for x in range(1, n+1))
        self.assertEqual(row['sum_max_primitive'], total)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'average.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
