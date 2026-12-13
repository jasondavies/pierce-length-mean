from fractions import Fraction
import json
from math import prod
from pathlib import Path
import unittest

from odd_visit_weights import OddVisitWeights
from residue_l1 import (convolution_term, examples, shifted_kernel,
                        shifted_product, shifted_stationary_error, trimmed_density)
from residue_profile import second_moment, stationary_profile
from visit_spectral import valuation_weights
from windows import period_phase, subsets


class ResidueConvergence(unittest.TestCase):
    def test_shifted_kernel_by_forward_images(self):
        words = list(subsets(2, 8))
        full = {w: trimmed_density(w, (), 0) for w in words}
        for u in words:
            for v in words:
                for j in (-1, 0, 1, 2, 4):
                    self.assertEqual(shifted_product(full[u], full[v], j),
                                     shifted_kernel(u, v, j))

    def test_trim_at_mismatch_after_removing_common_suffix(self):
        primes = (3, 5, 7)
        for u, v in (((3,), (5,)), ((3, 4), (2, 6)), ((3, 5), (2, 3, 6))):
            self.assertNotEqual(u[-1], v[-1])
            for cap in (1, 2):
                base = shifted_product(*(trimmed_density(w, primes, cap)
                                         for w in (u, v)))
                forced = {p for p in primes if (u[-1]*v[-1]) % p == 0}
                free = [p for p in primes if prod(u+v) % p != 0]
                envelope = (Fraction(2**cap, 2**len(forced))
                            *prod(1-Fraction(1, 2*p) for p in free))
                self.assertLessEqual(base, envelope*shifted_kernel(u, v, 0))
                for suffix in ((7,), (8,), (7, 8)):
                    both = shifted_product(*(trimmed_density(w+suffix, primes, cap)
                                             for w in (u, v)))
                    self.assertLessEqual(both, period_phase(suffix)[0]*base)

    def test_valuation_convolution_by_direct_reverse_count(self):
        engine = OddVisitWeights(8)
        for q in range(1, 9):
            for x in range(engine.periods[q]):
                for v, term in enumerate(engine.terms(q, x)):
                    self.assertEqual(convolution_term(q, x, v), Fraction(term, q))
        engine.count.cache_clear()

    def test_orbit_correlation_identity(self):
        for modulus in (1, 3, 15, 27, 105, 315):
            h = stationary_profile(modulus)
            for q in (7, 16, 39):
                weights = valuation_weights(q, exact=True)
                corr = [shifted_product(h, h, j) for j in range(len(weights))]
                expected = sum(w*t*corr[abs(u-v)]
                               for u, w in enumerate(weights)
                               for v, t in enumerate(weights))
                expected -= sum(weights)**2*second_moment(modulus)
                self.assertEqual(shifted_stationary_error(q, modulus), expected)

    def test_saved_examples(self):
        path = Path(__file__).resolve().parents[1]/"data"/"residue_l1.json"
        self.assertEqual(json.loads(path.read_text()), json.loads(json.dumps(examples())))


if __name__ == "__main__":
    unittest.main()
