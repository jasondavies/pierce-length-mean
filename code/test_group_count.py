import json
from collections import defaultdict
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import unittest

from group_count import (actual_pair, analyze, eligible, guard, odd, pair_checks,
                         report, walk_back)
from reverse_coding import affine, prefix


class GroupCount(unittest.TestCase):
    def test_slices_of_earlier_words(self):
        for length in range(1, 6):
            for word in combinations(range(1, 17), length):
                if guard(word, 3):
                    for i in range(length):
                        self.assertTrue(guard(word[i:], 3))
        self.assertFalse(guard((5, 10), 3))
        self.assertFalse(guard((5, 11), 3))
        self.assertTrue(guard((5, 12), 3))
        self.assertFalse(eligible((5, 12), 3))

    def test_smooth_shared_prime_power(self):
        # In the congruence hd | u-vE, here h and d have a common factor.
        left, right = (7, 11, 183), (45, 52, 61)
        self.assertTrue(eligible(left, 3) and eligible(right, 3))
        kind, row = analyze(left, right, 3)
        self.assertEqual(kind, 'disjoint')
        self.assertEqual((row['h'], row['overlap']), (3, 3))
        self.assertEqual(row['modulus'], 195)
        example = actual_pair(left, right, 184)
        self.assertEqual(example, dict(k=31, endpoint=4640756, starts=[279046052, 46819143]))
        for word, b in zip((left, right), example['starts']):
            digits, states = prefix(1 << 31, b, 184)
            self.assertEqual(word, digits)
            self.assertEqual(states[-1], example['endpoint'])

    def test_all_branches_and_forced_congruences(self):
        tables = [pair_checks(5, 29, 3, length) for length in (2, 3, 4)]
        covered = {key for row in tables for key in row['counts']}
        self.assertEqual(covered, {'both_last', 'disjoint', 'single_variable',
                                   'shared_variable', 'neither_last', 'incompatible'})
        for row in tables:
            for kind, example in row['examples'].items():
                left, right = tuple(example['left']), tuple(example['right'])
                for word, b in zip((left, right), example['starts']):
                    digits, states = prefix(1 << example['k'], b, row['hi'])
                    self.assertEqual(digits, word)
                    self.assertEqual(states[-1], example['endpoint'])
                if 'variable' in kind or kind == 'neither_last':
                    q = example['q']
                    self.assertEqual(prod(left) % q == prod(right) % q == 0,
                                     kind == 'shared_variable')

    def test_forward_earlier_prefix_against_local_competitors(self):
        n, start, stop, z = 1 << 16, 5, 32, 3
        by_end = defaultdict(list)
        for initial in range(1, n+1):
            word, states = prefix(n, initial, stop)
            if not states[-1] or not guard(word, z):
                continue
            local = tuple(a for a in word if a >= start)
            if local and local != word and eligible(local, z):
                by_end[states[-1], len(local)].append(word)
        tested, smaller, parity = 0, 0, 0
        for (r, length), words in by_end.items():
            competitors = [w for w, _ in walk_back(n, r, start, stop, length) if eligible(w, z)]
            for left in words:
                for right in competitors:
                    if left[-1] == right[-1]:
                        continue
                    result = analyze(left, right, z)
                    self.assertIsNotNone(result)
                    tested += 1
                    parity += ((left[-1] ^ right[-1]) & 1)
                    if result[0] == 'disjoint':
                        modulus = result[1]['modulus']
                        smaller += gcd(prod(left[:-1]), modulus) > 1
        self.assertGreater(min(tested, smaller, parity), 0)

    def test_odd_progression_compatibility_by_complete_period(self):
        for x in combinations(range(3, 11), 2):
            px, cx = affine(x)
            for y in combinations(range(3, 11), 2):
                py, cy = affine(y)
                m = odd(py)
                g = gcd(px, m)
                hits = [n for n in range(m) if (cx+px*n-cy) % m == 0]
                self.assertEqual(len(hits), g if (cx-cy) % g == 0 else 0)
                if hits:
                    self.assertEqual(hits, list(range(hits[0], m, m//g)))

    def test_saved_report(self):
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(report(), json.loads((root/'data/group_count.json').read_text()))


if __name__ == '__main__':
    unittest.main()
