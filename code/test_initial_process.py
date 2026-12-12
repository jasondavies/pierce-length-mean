from collections import Counter, defaultdict
from fractions import Fraction as Q
import json
from math import log, prod
from pathlib import Path
import unittest

from dyadic import trajectory
from initial_process import RATIOS, aggregated, band_visits, ratio_counts, real_gap_test
from windows import (density, literal_law, odd_grid, period_phase, subsets,
                     valuation)


class InitialProcess(unittest.TestCase):
    def test_direct_stopping_at_odd_part(self):
        for k in range(2, 11):
            for b in range(1, (1 << k)+1):
                for d in range(1, k):
                    rows = band_visits(k, b, d)
                    direct = [t for t in trajectory(k, b) if t[3] >= 1 << (k-d)]
                    self.assertEqual(rows, direct)
                    if rows:
                        gains = sum(t[4] for t in rows[:-1])
                        self.assertEqual(prod(Q(m << v, r) for m, _, r, _, v in rows[:-1]),
                                         Q(rows[0][3], rows[-1][3]))
                        self.assertLessEqual(gains, d)
                    for i, (m, q, r, _, _) in enumerate(rows):
                        qnext = (1 << k)//r
                        self.assertLessEqual(abs(log(Q(m, r))-log(Q(qnext, q))), 2/q)

    def test_real_no_selection_formula(self):
        for q in range(1, 7):
            for a, b in RATIOS[:-1]:
                self.assertEqual(real_gap_test(q, a, b), Q(1, max(q+1, (q*a+b-1)//b)))

    def test_marked_comparison(self):
        # Two marks plus a within-interval digit-gap event. Include both
        # empty prior words and consecutive selected digits in one interval.
        lo, reset, middle, hi, k = 2, 4, 7, 10, 12
        n = 1 << k

        def mark(w):
            out = []
            for x, y in ((lo, reset), (reset, middle), (middle, hi)):
                piece = tuple(a for a in w if x <= a < y)
                out.append((len(piece), valuation(piece),
                            sum(4*b >= 5*a and a % 2 for a, b in zip(piece, piece[1:]))))
            return tuple(out)

        groups = defaultdict(list)
        for w in subsets(lo, hi):
            groups[mark(w)].append(w)
        gaps = both = 0
        for target, choices in groups.items():
            true = literal_law(n, lo, reset, hi, False, lambda w: mark(w) == target)
            fresh = literal_law(n, lo, reset, hi, True, lambda w: mark(w) == target)
            j = sum(pair[1] for pair in target)
            den = n >> j
            contrast = Counter()
            for w in choices:
                p = Q(lo, hi*prod(w))
                contrast[w] += p
                contrast[tuple(a for a in w if a >= reset)] -= p
            for t in odd_grid(den, hi):
                total = Q()
                for w, p in contrast.items():
                    modulus = period_phase(w)[0]
                    x = t*pow(den, -1, modulus) % modulus
                    total += p*density(w, x)
                self.assertEqual(true.get((j, t), 0)-fresh.get((j, t), 0), Q(2*hi, den)*total)
                gaps += int(bool(total) and any(pair[2] for pair in target))
                both += int((j, t) in true and (j, t) in fresh)
        self.assertGreater(min(gaps, both), 0)

    def test_slow_and_fast_split(self):
        for b in range(1, 1 << 12):
            visits = band_visits(12, b, 9)
            counted = ratio_counts(visits)
            for j, (a, t) in enumerate(RATIOS):
                fast = sum((m << v)*t >= r*a for m, _, r, _, v in visits)
                by_class = sum(counted[i][0] if (t << i) >= a else
                               sum(m*(t << v) >= a*r and v == i for m, _, r, _, v in visits)
                               for i in range(5))
                self.assertEqual(fast, by_class)
                if j:
                    self.assertLessEqual(fast, 1+9*log(2)/log(a/t))
                if a <= 2*t:
                    self.assertEqual(len(visits)-fast, counted[0][0]-counted[0][j])

    def test_evidence(self):
        path = Path(__file__).resolve().parents[1]/'data'/'initial_process.json'
        report = json.loads(path.read_text())
        for row in report['exact']:
            self.assertEqual(aggregated(row['k'], row['distance']), row)
        for row in report['sampled']:
            self.assertEqual(row['selection'], 'sample')
            self.assertEqual(row['count'], sum(r[0] for r in row['valuation_by_ratio']))
            self.assertEqual(row['seed'], 20261212+row['k']+row['distance'])
            self.assertLessEqual(row['gain'], 2*row['distance']*row['numerators'])


if __name__ == '__main__':
    unittest.main()
