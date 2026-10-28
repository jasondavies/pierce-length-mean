from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
import json
from pathlib import Path
import unittest

from block_charge_certificate import certificate, initial_lengths, saved_requests
from level_blocks import block_length


def literal_blocks(exponent, numerator):
    """Forward divisions in the original denominator, with no inverse residues."""
    n = 1 << exponent
    blocks = []
    while numerator:
        remainder = n % numerator
        if remainder:
            level = exponent-((numerator & -numerator).bit_length()-1)
            if not blocks or blocks[-1][0] != level:
                charge = 1 if not blocks else blocks[-1][0]-level
                blocks.append([level, 0, charge])
            blocks[-1][1] += 1
        numerator = remainder
    return blocks


@lru_cache(None)
def rational_ancestors(x):
    """Independent literal rational inverse tree, recording source exponents."""
    counts = Counter({x.denominator.bit_length()-1: 1})
    for a in range(1, x.denominator//x.numerator):
        parent = (1-x)/a
        d = parent.denominator
        if d & (d-1) == 0:
            counts.update(dict(rational_ancestors(parent)))
    return tuple(sorted(counts.items()))


def exact_rational_margin(level, bound):
    result = Counter()
    for mu in range(3, 1 << level, 2):
        x = Fraction(mu, 1 << level)
        length = block_length(level, mu)
        result[0] += bound-length
        for a in range(2, (1 << level)//mu, 2):
            parent = (1-x)/a
            d = parent.denominator
            if d & (d-1) == 0:
                v = (a & -a).bit_length()-1
                for h, count in rational_ancestors(parent):
                    result[h-level] += (bound*v-length)*count
    return result


class BlockChargeCertificates(unittest.TestCase):
    def test_initial_dynamic_program_matches_literal_blocks(self):
        for level in range(2, 13):
            lengths = initial_lengths(level)
            for mu in range(3, 1 << level, 2):
                self.assertEqual(lengths[mu//2], block_length(level, mu))

    def test_trajectory_charge_telescopes(self):
        for exponent in range(1, 13):
            for numerator in range(1, (1 << exponent)+1):
                blocks = literal_blocks(exponent, numerator)
                charge = sum(row[2] for row in blocks)
                expected = 1+blocks[0][0]-blocks[-1][0] if blocks else 0
                self.assertEqual(charge, expected)
                self.assertLessEqual(charge, max(0, exponent-1))
                for level, visits, _ in blocks:
                    self.assertGreaterEqual(level, 2)
                    self.assertGreaterEqual(visits, 1)

    def test_full_polynomial_and_domination_against_rational_inverse_trees(self):
        for level in range(2, 8):
            last = (1 << level)//3-1
            last -= last % 2
            for bound in (1, 3):
                full = certificate(level, bound, last)['margin_coefficients']
                lower = certificate(level, bound)['margin_coefficients']
                exact = exact_rational_margin(level, bound)
                degree = max(max(exact), len(full)-1, len(lower)-1)
                for h in range(degree+1):
                    self.assertEqual(full[h] if h < len(full) else 0, exact[h])
                    self.assertGreaterEqual(exact[h], lower[h] if h < len(lower) else 0)
        rational_ancestors.cache_clear()

    def test_certificates_against_literal_odd_and_full_grids(self):
        for level in range(2, 10):
            polynomial = certificate(level)['margin_coefficients']
            cumulative = list(accumulate(polynomial))
            for exponent in range(level, level+4):
                for odd_only in (False, True):
                    actual = 0
                    for numerator in range(1, (1 << exponent)+1, 2 if odd_only else 1):
                        actual += sum(3*charge-visits for k, visits, charge
                                      in literal_blocks(exponent, numerator) if k == level)
                    h = exponent-level
                    lower = ((polynomial[h] if h < len(polynomial) else 0) if odd_only
                             else cumulative[min(h, len(cumulative)-1)])
                    self.assertGreaterEqual(actual, lower)

    def test_saved_certificates_reproduce(self):
        root = Path(__file__).resolve().parents[1]
        rows = json.loads((root/'data/block_charge_certificates.json').read_text())['certificates']
        self.assertEqual(len(rows), len(saved_requests()))
        for request, row in zip(saved_requests(), rows):
            self.assertEqual(certificate(*request), row)
            self.assertTrue(row['all_original_exponents_certified'])
            if (row['level'], row['retained_entry_quotient_cutoff']) != (12, 50):
                self.assertTrue(row['odd_input_bound_certified'])

    def test_cumulative_condition_is_weaker_than_coefficient_condition(self):
        minimal = certificate(12)
        self.assertEqual(minimal['margin_coefficients'][-1], -2)
        self.assertTrue(minimal['all_original_exponents_certified'])
        self.assertFalse(minimal['odd_input_bound_certified'])
        self.assertTrue(certificate(12, cutoff=56)['odd_input_bound_certified'])

    def test_negative_branches_cannot_be_omitted(self):
        with self.assertRaisesRegex(ValueError, 'negative contribution'):
            certificate(10, cutoff=16)
        with self.assertRaisesRegex(ValueError, 'cutoff must be even'):
            certificate(10, cutoff=19)


if __name__ == '__main__':
    unittest.main()
