from fractions import Fraction
import json
from pathlib import Path
import unittest

from block_first_tail import certificate, divisor_sum, factor_trial, log_two_bounds, odd_quotient_count
from level_blocks import block_length


class BlockFirstTail(unittest.TestCase):
    def test_hyperbola_counts_against_direct_small_grids(self):
        for n in range(1, 1000):
            self.assertEqual(divisor_sum(n), sum(n//m for m in range(1, n+1)))
            self.assertEqual(odd_quotient_count(n), sum((n//m) % 2 for m in range(1, n+1, 2)))
        for k in range(2, 13):
            n = 1 << k
            tau = 1
            for _, e in factor_trial(n-1):
                tau *= e+1
            count = divisor_sum(n)-3*divisor_sum(n//2)+2*divisor_sum(n//4)-tau+1
            self.assertEqual(count, sum(block_length(k, mu) > 1 for mu in range(3, n, 2)))

    def test_certificate_and_rational_separation(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/block_metric_counterexample.json').read_text())
        self.assertEqual(saved, json.loads(json.dumps(certificate())))
        lower, upper = log_two_bounds()
        # Independent series log(2)=sum_{j>=1} 1/(j*2^j).
        other_lower = sum((Fraction(1, j*(1 << j)) for j in range(1, 61)), Fraction())
        other_upper = other_lower+Fraction(1, 61*(1 << 60))
        self.assertLess(lower, other_lower)
        self.assertLess(other_upper, upper)
        self.assertLess(upper, Fraction(693148, 1000000))
        self.assertGreater(Fraction(**saved['first_tail']), Fraction(693148, 1000000))
        self.assertGreater(Fraction(**saved['certified_excess_lower']), Fraction(1, 1000000))


if __name__ == '__main__':
    unittest.main()
