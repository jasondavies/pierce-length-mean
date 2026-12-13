from collections import Counter
from itertools import accumulate
import json
from pathlib import Path
import unittest

from block_margin_certificate import certificate
from level_blocks import AncestorPolynomials, forward_entry_histogram


class BlockMarginCertificates(unittest.TestCase):
    def test_full_cutoff_matches_independent_entry_polynomial(self):
        for level in range(2, 10):
            row = certificate(level, cutoff=3)
            engine = AncestorPolynomials((1 << level)//3)
            law = engine.entrance_law(level)
            exact = Counter()
            for (h, length), count in law.items():
                exact[h-level] += (3-length)*count
            degree = max(max(exact), len(row['margin_coefficients'])-1)
            actual = row['margin_coefficients']+[0]*(degree+1-len(row['margin_coefficients']))
            self.assertEqual(actual, [exact[h] for h in range(degree+1)])
            engine.count.cache_clear()

    def test_omitted_polynomial_is_coefficientwise_nonnegative(self):
        for level in range(2, 11):
            lower = certificate(level)['margin_coefficients']
            engine = AncestorPolynomials((1 << level)//3)
            law = engine.entrance_law(level)
            exact = Counter()
            for (h, length), count in law.items():
                exact[h-level] += (3-length)*count
            for h in range(max(max(exact), len(lower)-1)+1):
                self.assertGreaterEqual(exact[h], lower[h] if h < len(lower) else 0)
            engine.count.cache_clear()

    def test_certificate_lower_bounds_literal_full_grid_margins(self):
        for level in range(2, 10):
            row = certificate(level)
            partials = list(accumulate(row['margin_coefficients']))
            for k in range(level, level+4):
                histogram = forward_entry_histogram(k, level, odd_only=False)
                actual = sum((3-j)*count for j, count in histogram.items())
                self.assertGreaterEqual(actual, partials[min(k-level, len(partials)-1)])

    def test_saved_certificates_reproduce_and_cover_every_later_exponent(self):
        root = Path(__file__).resolve().parents[1]
        rows = json.loads((root/'data/block_margin_certificates.json').read_text())['certificates']
        self.assertEqual([row['level'] for row in rows], list(range(2, 15)))
        for row in rows:
            self.assertEqual(certificate(row['level']), row)
            self.assertTrue(row['all_original_exponents_certified'])
            self.assertTrue(row['odd_input_bound_certified'])
            self.assertGreaterEqual(row['final_cumulative_margin'], 0)

    def test_negative_states_cannot_be_discarded(self):
        with self.assertRaisesRegex(ValueError, 'negative contribution'):
            certificate(13, cutoff=139)


if __name__ == '__main__':
    unittest.main()
