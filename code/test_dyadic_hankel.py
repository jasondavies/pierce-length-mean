from fractions import Fraction
import json
from pathlib import Path
from random import Random
import unittest

from dyadic_hankel import (dyadic_in_cylinder, invariant, odd_word, orbit,
                           witnesses)


def rational_determinant(matrix):
    a = [row[:] for row in matrix]
    value = Fraction(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j,len(a)) if a[i][j]), None)
        if pivot is None:
            return Fraction()
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        p = a[j][j]
        value *= p
        for i in range(j+1,len(a)):
            multiplier = a[i][j]/p
            for l in range(j+1,len(a)):
                a[i][l] -= multiplier*a[j][l]
    return value


def measure_invariant(k, numerator, rank):
    _, qs = orbit(k, numerator)
    weights = [Fraction(1)]
    for i in range(len(qs)-2, -1, -1):
        tail = [weight/(qs[i+1+j]-qs[i]) for j,weight in enumerate(weights)]
        weights = [1-sum(tail)]+tail
    assert sum(weights) == 1 and all(w>0 for w in weights)
    hs = [sum((w*Fraction((q-qs[0])**s,q) for w,q in zip(weights,qs)), Fraction())
          for s in range(2*rank-1)]
    assert hs[0] == Fraction(numerator,1 << k)
    return (1 << k)*rational_determinant([[hs[i+j] for j in range(rank)]
                                        for i in range(rank)])


class DyadicHankel(unittest.TestCase):
    def test_binary_hankel_parity_for_varied_odd_words(self):
        rng = Random(20261028)
        for rank in range(2,8):
            for _ in range(12):
                increments = [2*rng.randrange(1,5) for _ in range(2*rank-4)]
                word = [1]
                binary = [1]
                for step in increments:
                    word.append(word[-1]+step)
                    binary.append((binary[-1]+step//2) % 2)
                k,b = dyadic_in_cylinder(word)
                self.assertEqual(orbit(k,b)[1][:len(word)],word)
                value = invariant(k,b,rank)
                self.assertEqual(value % (1 << (rank-1)),0)
                small = rational_determinant(
                    [[Fraction(binary[i+j]) for j in range(rank-1)]
                     for i in range(rank-1)])
                self.assertEqual((value >> (rank-1)) % 2, small % 2)

    def test_witnesses_against_full_positive_tail_measure(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/dyadic_hankel.json').read_text())
        self.assertEqual(saved, witnesses())
        for row in saved:
            rank, k, b = row['rank'], row['exponent'], row['numerator']
            self.assertEqual(measure_invariant(k,b,rank), row['invariant'])
            self.assertEqual((row['invariant'] & -row['invariant']).bit_length()-1,
                             rank-1)
            self.assertTrue(all(m%2 for m in row['initial_remainders']))

    def test_divisibility_on_small_actual_blocks_including_scaling(self):
        def valuation(m):
            return (m & -m).bit_length()-1
        for k in range(2,10):
            for b in range(1,1 << k):
                ms, _ = orbit(k,b)
                v = valuation(b)
                for rank in range(2,5):
                    size = 2*rank-2
                    if len(ms) >= size and all(valuation(m)==v for m in ms[:size]):
                        value = invariant(k,b,rank)
                        self.assertGreater(value,0)
                        self.assertEqual(value % (1 << (v+rank-1)),0)
                        self.assertEqual(value, (1 << v)*invariant(k-v,b >> v,rank))

    def test_low_rank_identifications(self):
        def det3(a):
            return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
                    -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
                    +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
        for k in range(2,9):
            for b in range(1,1 << k):
                ms, qs = orbit(k,b)
                if len(ms)>=2:
                    self.assertEqual(invariant(k,b,2), ms[0]-ms[1])
                if len(ms)>=4:
                    d=[ms[i]-ms[i+1] for i in range(3)]
                    inc=[qs[i+1]-qs[i] for i in range(3)]
                    self.assertEqual(invariant(k,b,3),d[0]*inc[1]-d[1]*inc[0])
                if len(ms)>=6:
                    d=[ms[i]-ms[i+1] for i in range(3)]
                    inc=[qs[i+1]-qs[i] for i in range(4)]
                    nodes=[q-qs[0] for q in qs[:4]]
                    last=[inc[i]*(nodes[i]+nodes[i+1])+inc[i+1] for i in range(3)]
                    self.assertEqual(invariant(k,b,4),det3([d,inc[:3],last]))

    def test_sharp_valuation_survives_longer_odd_prefixes(self):
        for rank in range(2,8):
            for extra in (0,5,20):
                word = odd_word(rank)
                last = word[-1]
                word.extend(last+2*j for j in range(1,extra+1))
                k,b = dyadic_in_cylinder(word)
                self.assertEqual(orbit(k,b)[1][:len(word)],word)
                value = invariant(k,b,rank)
                self.assertEqual(value & -value, 1 << (rank-1))


if __name__ == '__main__':
    unittest.main()
