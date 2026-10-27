"""Residue enumeration and direct dyadic trees check the new identities."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import unittest

from ancestor_averages import average_product, entry_polynomial, evaluate_half, local_counterexample
from level_blocks import AncestorPolynomials


def direct_ancestors(level, mu, first_even_only=False):
    counts = Counter()
    seen = set()
    stack = [(level, mu, True)]
    while stack:
        k, numerator, first = stack.pop()
        assert (k, numerator) not in seen
        seen.add((k, numerator))
        counts[k-level] += 1
        n = 1 << k
        for a in range(1, n//numerator):
            if first and first_even_only and a % 2:
                continue
            v = (a & -a).bit_length()-1
            u = a >> v
            if (n-numerator) % u == 0:
                parent = (n-numerator)//u
                assert divmod(1 << (k+v), parent) == (a, (1 << v)*numerator)
                stack.append((k+v, parent, False))
    return tuple(counts[j] for j in range(max(counts)+1))


class AncestorAverages(unittest.TestCase):
    def test_residue_average_equals_product(self):
        engine = AncestorPolynomials(10)
        for q in range(1, 11):
            expected = average_product(q)
            totals = [0]*len(expected)
            entries = Fraction()
            for r in range(engine.moduli[q]):
                p = engine.count(q, r)
                for j, c in enumerate(p):
                    totals[j] += c
                entries += evaluate_half(entry_polynomial(engine, q, r))
            self.assertEqual(tuple(Fraction(c, engine.moduli[q]) for c in totals), expected)
            self.assertEqual(evaluate_half(expected), q)
            self.assertEqual(entries/engine.moduli[q], 1+(q-1)//2)

    def test_endpoint_recursion_and_exact_ratio_identity(self):
        engine = AncestorPolynomials(65)
        for h in range(1, 7):
            q = (1 << h)+1
            g = evaluate_half(engine.count(q, 0))
            terminal_sum = Fraction()
            for j in range(1, h+1):
                last = 1 << j
                modulus = engine.moduli[last-1]
                residue = pow(last, -1, modulus)
                terminal_sum += evaluate_half(engine.count(last-1, residue))/last
            self.assertEqual(g, 2+2*terminal_sum)
            self.assertGreaterEqual(g, h+2)
            self.assertLessEqual(g, (1 << h)+1)
            correction = sum((evaluate_half(engine.count((1 << (j-1))+1, 0))/(1 << j)
                              for j in range(2, h+1)), Fraction())
            f = evaluate_half(engine.count(q, 1))
            a = evaluate_half(entry_polynomial(engine, q, 1))
            self.assertEqual(f-4*a, correction-5)

    def test_endpoint_mass_against_forward_terminal_digits(self):
        # All ancestors ending at a digit <= 16 have exponent at most 15.
        masses = {h: Fraction() for h in range(1, 5)}
        for level in range(1, 16):
            n = 1 << level
            counts = Counter()
            for mu in range(1, n, 2):
                remainder = mu
                while remainder:
                    digit, remainder = divmod(n, remainder)
                counts[digit] += 1
            for h in masses:
                masses[h] += Fraction(sum(c for a, c in counts.items() if a <= 1 << h), n)
        engine = AncestorPolynomials(17)
        for h, mass in masses.items():
            g = evaluate_half(engine.count((1 << h)+1, 0))
            self.assertEqual(g, 2+2*mass)

    def test_local_counterexample_against_integer_ancestors(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/ancestor_counterexample.json').read_text())
        actual = json.loads(json.dumps(local_counterexample()))
        self.assertEqual(saved, actual)
        self.assertEqual(direct_ancestors(9, 77), tuple(actual['ancestor_polynomial']))
        self.assertEqual(direct_ancestors(9, 77, True), tuple(actual['entry_polynomial']))
        self.assertEqual(Fraction(**actual['ratio']), Fraction(45, 11))
        self.assertGreater(Fraction(**actual['ratio']), 4)


if __name__ == '__main__':
    unittest.main()
