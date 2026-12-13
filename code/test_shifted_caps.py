from fractions import Fraction
import csv
import json
from math import isqrt, log, sqrt
from pathlib import Path
from random import Random
import unittest

from mean_residuals import sample
from shifted_caps import certificate, certificates

ROOT = Path(__file__).resolve().parents[1]


class ShiftedCaps(unittest.TestCase):
    def test_integer_analytic_certificates(self):
        saved = json.loads((ROOT/'data/shifted_cap_certificates.json').read_text())
        self.assertEqual(saved, json.loads(json.dumps(certificates())))
        for row in saved:
            k, m, t, s = (row[key] for key in ['k','odd_parameter','max_cap','max_shift'])
            u = sum(2-(d*d == m) for d in range(1, isqrt(m)+1) if m % d == 0)
            self.assertEqual(u, row['divisor_count'])
            short_lower = Fraction(k, 3*m)**u/8
            tail_upper = 3*t*(1 << s)*(k+1)**(2*t-1)
            self.assertGreater(short_lower, tail_upper)
            self.assertEqual(short_lower/tail_upper, Fraction(**row['criterion_ratio']))
        # A failed sufficient test must not be labeled an actual counterexample.
        self.assertFalse(certificate(1000, 15, 5, 10)['criterion_holds'])

    def test_sampler_against_exact_fraction_algorithm(self):
        k, count, seed = 7, 100, 424242
        rng = Random(seed)
        values = []
        for _ in range(count):
            x = Fraction(rng.randrange(1, (1 << k)+1), 1 << k)
            ell = 0
            while x:
                x = 1-(x.denominator//x.numerator)*x
                ell += 1
            values.append(ell)
        row = sample(k, count, seed)
        self.assertEqual(row['sum_length'], sum(values))
        self.assertEqual(row['sum_squared_length'], sum(v*v for v in values))

    def test_saved_sample_moment_consistency(self):
        with (ROOT/'data/mean_residuals.csv').open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual([int(r['k']) for r in rows], [64,128,256,512,1024,2048,4096])
        for row in rows:
            k,n,s,s2 = (int(row[key]) for key in ['k','samples','sum_length','sum_squared_length'])
            self.assertAlmostEqual(float(row['mean']), s/n)
            self.assertAlmostEqual(float(row['standard_error']), sqrt((n*s2-s*s)/(n*n*(n-1))))
            self.assertAlmostEqual(float(row['mean_minus_alpha_k']), s/n-k*log(2)/(1+log(2)))


if __name__ == '__main__':
    unittest.main()
