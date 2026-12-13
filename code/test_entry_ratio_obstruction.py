from fractions import Fraction
import json
from math import gcd
from pathlib import Path
import unittest

from ancestor_averages import entry_polynomial, evaluate_half
from entry_ratio_obstruction import certificates, construction, direct_inverse_polynomials
from level_blocks import AncestorPolynomials


class EntryRatioObstruction(unittest.TestCase):
    def test_saved_certificates_and_actual_ancestors(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/entry_ratio_obstruction.json').read_text())
        self.assertEqual(saved, json.loads(json.dumps(certificates())))
        self.assertGreater(Fraction(**saved[-1]['ratio']), 150)
        for row in saved[:-1]:
            full, entry = direct_inverse_polynomials(row['exponent'], row['odd_numerator'])
            self.assertEqual(full, tuple(row['ancestor_polynomial']))
            self.assertEqual(entry, tuple(row['entry_polynomial']))

    def test_unit_averaging_bound(self):
        for h in (3, 4):
            q = 1 << h
            engine = AncestorPolynomials(q)
            modulus = engine.moduli[q//2]
            units = [u for u in range(modulus) if gcd(u, modulus) == 1]
            entries = []
            for unit in units:
                _, primes, complement, r = construction(engine, q, unit)
                self.assertEqual(gcd(complement, modulus), 1)
                self.assertTrue(all(complement % p == 0 for p in primes))
                entries.append(evaluate_half(entry_polynomial(engine, q, r)))
            density = Fraction(len(units), modulus)
            self.assertLessEqual(sum(entries)/len(entries), 1+(h-1)/density)


if __name__ == '__main__':
    unittest.main()
