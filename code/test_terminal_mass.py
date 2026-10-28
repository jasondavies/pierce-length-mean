from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path
import unittest

from ancestor_averages import evaluate_half
from level_blocks import AncestorPolynomials
from terminal_mass import terminal_masses


class TerminalMass(unittest.TestCase):
    def test_discounted_recursion_against_full_polynomials(self):
        engine = AncestorPolynomials(65)
        for h, value in enumerate(terminal_masses(6), 1):
            self.assertEqual(value, evaluate_half(engine.count((1 << h)+1, 0)))

    def test_actual_distribution_and_complete_small_cutoff_mass(self):
        root = Path(__file__).resolve().parents[1]/'data'
        with (root/'terminal_distribution.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        histograms = {}
        for row in rows:
            k, j, count = (int(row[key]) for key in ('k', 'terminal_exponent', 'odd_inputs'))
            histograms.setdefault(k, {})[j] = count
            self.assertAlmostEqual(count/(1 << (k-1)),
                                   float(row['conditional_probability']), places=14)
        self.assertEqual(sorted(histograms), list(range(1, 28)))
        for k, counts in histograms.items():
            self.assertEqual(sum(counts.values()), 1 << (k-1))
            if k <= 10:
                n = 1 << k
                direct = Counter()
                for b in range(1, n, 2):
                    m = b
                    while m:
                        q, m = divmod(n, m)
                    self.assertEqual(q & (q-1), 0)
                    direct[q.bit_length()-1] += 1
                self.assertEqual([counts[j] for j in range(1, k+1)],
                                 [direct[j] for j in range(1, k+1)])
        for h, value in enumerate(terminal_masses(4), 1):
            # The valuation budget excludes every larger original exponent.
            cutoff = (1 << h)-1
            total = sum((Fraction(sum(c for j, c in histograms[k].items() if j <= h),
                                  1 << (k-1)) for k in range(1, cutoff+1)), Fraction())
            self.assertEqual(value, 2+total)


if __name__ == '__main__':
    unittest.main()
