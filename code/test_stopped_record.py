from collections import Counter
from fractions import Fraction as Q
import json
from math import prod
from pathlib import Path
import unittest

from dyadic import v2
from stopped_record import cross, grid, model, record_cutoff, report
from windows import subsets


class StoppedRecordTests(unittest.TestCase):
    def test_adaptive_atoms(self):
        for D in (1, 2, 3, 4):
            for odd in (False, True):
                masses = Counter()
                for word in subsets(1, 1 << D):
                    for v in range(1 if odd else D+1):
                        j = v
                        end = 1
                        seen = []
                        for q in range(1, (1 << D)+1):
                            if q.bit_length()+j > D:
                                end = q
                                break
                            if q in word:
                                j += v2(q)
                                seen.append(q)
                        seen = tuple(seen)
                        self.assertEqual(record_cutoff(D, v, seen), end)
                        denom = 1 if odd else 1 << min(v+1, D)
                        masses[v, seen] += Q(1, denom*(1 << D)*prod(word))
                self.assertEqual(masses, model(D, odd))

    def test_crossing_interval_mass_and_weight(self):
        D = 4
        for odd in (True, False):
            law = model(D, odd)
            actual = grid(12, D, odd)
            for B in (1, 4, 9, 24, 64, 512):
                grouped = Counter()
                real = Counter()
                for (v, w), mass in law.items():
                    part = cross(w, B)
                    if part is None:
                        continue
                    self.assertGreater(prod(part), B)
                    self.assertLessEqual(prod(part[:-1]), B)
                    power = D-sum(map(v2, part[:-1]))
                    self.assertLess(part[-1], 1 << power)
                    self.assertLessEqual(1+len(w), 1+(1 << power))
                    grouped[v, part] += actual.get((v, w), 0)
                    real[v, part] += mass
                for (v, part), mass in real.items():
                    pv = Q(1) if odd else Q(1, 1 << (v+1))
                    self.assertEqual(mass, pv/(prod(part)*(part[-1]+1)))
                    self.assertLessEqual(abs(grouped[v, part]-mass), Q(4, 1 << 12))

    def test_information_bounds(self):
        for odd in (True, False):
            D = 4
            law = model(D, odd)
            for k in (6, 9, 13):
                actual = grid(k, D, odd)
                tv = sum(max(0, q-actual.get(a, 0)) for a, q in law.items())
                for j in range(9):
                    heavy = sum(q for q in law.values() if q <= Q(1 << j, 1 << k))
                    light = sum(q for q in law.values() if q < Q(1, 1 << (k+j)))
                    self.assertLessEqual(tv, heavy+Q(4, 1 << j))
                    self.assertGreaterEqual(tv, light-Q(1, 1 << j))

    def test_constants_and_report(self):
        saved = Path(__file__).resolve().parent.parent / 'data' / 'stopped_record.json'
        data = report()
        self.assertEqual(data, json.loads(saved.read_text()))
        for row, cap in zip(data['constants'], ('1.465109', '2.951091')):
            self.assertLess(Q(row['upper_F']), Q(cap))


if __name__ == '__main__':
    unittest.main()
