from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import unittest

from ancestor_averages import average_product
from odd_visit_weights import OddVisitWeights, witnesses


class OddVisits(unittest.TestCase):
    def test_full_grid_forward_counts(self):
        for k in range(2, 10):
            n = 1 << k
            forward = Counter()
            for b in range(1, n+1):
                m = b
                seen = set()
                while m:
                    mu = m//(m & -m)
                    if mu > 1:
                        self.assertNotIn(mu, seen)
                        seen.add(mu)
                        forward[mu] += 1
                    m = n % m
            engine = OddVisitWeights(n//3)
            for mu in range(3, n, 2):
                q = n//mu
                residue = mu*pow(n, -1, engine.periods[q]) % engine.periods[q]
                self.assertEqual(engine.weight(q, residue), forward[mu])

    def test_period_and_residue_average(self):
        engine = OddVisitWeights(12)
        for q in range(1, 13):
            period = engine.periods[q]
            total = sum(engine.weight(q, r) for r in range(period))
            expected = sum((sum(average_product(q >> v)[:v+1])
                            for v in range(q.bit_length())), Fraction())
            self.assertEqual(Fraction(total, period), expected)
            for r in range(min(period, 20)):
                self.assertEqual(engine.weight(q, r), engine.weight(q, r+period))
            if q % 2 == 0 and q < 12:
                for r in range(min(period, 20)):
                    self.assertEqual(engine.weight(q, r), engine.weight(q+1, r))

    def test_saved_witnesses_with_direct_inverse_verification(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/odd_visit_witnesses.json').read_text())
        self.assertEqual(saved, json.loads(json.dumps(witnesses())))
        last = saved[-1]
        self.assertEqual(last['exponent'], 211)
        self.assertEqual(last['visiting_inputs'], 707)
        self.assertEqual(last['ancestors_by_valuation'], [534,82,20,60,8,2,1])
        self.assertGreater(Fraction(**last['scaled_probability']), 8)


if __name__ == '__main__':
    unittest.main()
