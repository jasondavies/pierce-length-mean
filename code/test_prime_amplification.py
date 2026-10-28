from fractions import Fraction
import json
from math import gcd, prod
from pathlib import Path
import unittest

from ancestor_averages import average_product, evaluate_half
from entry_ratio_obstruction import direct_inverse_polynomials
from level_blocks import AncestorPolynomials
from prime_amplification import certificates, odd_average, primes_between, same_level_ancestors

ROOT = Path(__file__).resolve().parents[1]


def add_polynomial(total, polynomial):
    if len(total) < len(polynomial):
        total.extend([0]*(len(polynomial)-len(total)))
    for j, value in enumerate(polynomial):
        total[j] += value


class PrimeAmplification(unittest.TestCase):
    def test_coefficientwise_amplification_on_complete_periods(self):
        for q in (8, 10, 12, 16):
            lower = q//2
            engine = AncestorPolynomials(q)
            modulus = engine.moduli[lower]
            primes = primes_between(lower, q)
            product = prod(primes)
            actual, selected, small_sum = [], [], []
            for s in range(modulus):
                add_polynomial(actual, engine.count(q, (1-product*s) % engine.moduli[q]))
                add_polynomial(selected, [1])
                add_polynomial(small_sum, engine.count(lower, s))
                for p in primes:
                    self.assertEqual(gcd(product//p, modulus), 1)
                    add_polynomial(selected, engine.count(lower, ((product//p)*s) % modulus))
            expected = [len(primes)*value for value in small_sum]
            expected[0] += modulus
            self.assertEqual(selected, expected)
            for j, value in enumerate(selected):
                self.assertGreaterEqual(actual[j], value)
            self.assertEqual(tuple(Fraction(value, modulus) for value in small_sum), average_product(lower))
            self.assertEqual(Fraction(small_sum[0], modulus), odd_average(lower))
            self.assertEqual(evaluate_half(small_sum)/modulus, lower)

    def test_certificates_and_literal_integer_ancestors(self):
        saved = json.loads((ROOT/'data/prime_amplification.json').read_text())
        self.assertEqual(json.loads(json.dumps(certificates())), saved)
        for row in saved:
            q, k, mu = row['quotient'], row['exponent'], row['odd_numerator']
            self.assertEqual((1 << k)//mu, q)
            self.assertGreater(mu, 1)
            self.assertEqual(mu % 2, 1)
            self.assertGreaterEqual(row['odd_ancestor_count'], row['odd_branch_lower'])
            self.assertGreaterEqual(row['odd_branch_lower'], Fraction(**row['odd_branch_average']))
            self.assertGreaterEqual(Fraction(**row['discounted_ancestor_count']),
                                    Fraction(**row['discounted_branch_lower']))
            self.assertGreaterEqual(Fraction(**row['discounted_branch_lower']),
                                    Fraction(**row['discounted_branch_average']))
            ancestors = same_level_ancestors(k, mu)
            self.assertEqual(len(ancestors), row['odd_ancestor_count'])
            for b in ancestors:
                m = b
                while m > mu:
                    m = (1 << k) % m
                self.assertEqual(m, mu)
            self.assertEqual(Fraction(mu*len(ancestors), 1 << k),
                             Fraction(**row['scaled_visit_probability_lower']))
            if q <= 32:
                polynomial, _ = direct_inverse_polynomials(k, mu)
                self.assertEqual(list(polynomial), row['ancestor_polynomial'])
                self.assertEqual(evaluate_half(polynomial), Fraction(**row['discounted_ancestor_count']))


if __name__ == '__main__':
    unittest.main()
