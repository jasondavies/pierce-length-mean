from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import json
import unittest

from harmonic_obstruction import Amplification, certificates


class HarmonicObstruction(unittest.TestCase):
    def test_nonnegative_double_sum_against_direct_valuation_average(self):
        a = Amplification(8)
        for cap in range(4):
            direct = Fraction()
            for e in product(range(cap+1), repeat=len(a.primes)):
                probability = prod(((1-Fraction(1,p))*Fraction(1,p**v)
                                    for p,v in zip(a.primes,e)),start=Fraction(1))
                direct += probability*a.amplitude(e)
            result = a.finite_average(cap)
            self.assertEqual(direct, Fraction(**result['partial_average']))
            mean = Fraction(sum(a.values),a.period)
            prime_product = prod((1+Fraction(1,p) for p in a.primes),start=Fraction(1))
            self.assertEqual(mean/(2*prime_product), a.composite_product())

    def test_saved_crt_and_averaging_certificates(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/harmonic_obstruction.json').read_text())
        self.assertEqual(saved, json.loads(json.dumps(certificates())))
        for row in saved['averages']:
            target = Fraction(**row['composite_product'])
            partial = Fraction(**row['partial_average'])
            remainder = Fraction(**row['remainder_upper'])
            self.assertLess(partial,target)
            self.assertLess(target,partial+remainder)
        crt=saved['crt']
        self.assertEqual(crt['root'],1-crt['difference'])
        self.assertGreaterEqual(crt['actual_odd_ancestor_count'],crt['selected_branch_lower'])
        for digit in crt['selected_digits']:
            self.assertEqual(crt['difference'] % digit,0)
        # Independent integer tree, without residue reductions or caching.
        stack=[(crt['large_cutoff'],crt['root'])]
        counted=0
        while stack:
            cutoff,value=stack.pop()
            counted+=1
            for a in range(1,cutoff,2):
                if (1-value) % a == 0:
                    stack.append((a,(1-value)//a))
        self.assertEqual(counted,crt['actual_odd_ancestor_count'])



if __name__ == '__main__':
    unittest.main()
