from collections import defaultdict
from fractions import Fraction
import json
from math import factorial, gcd, prod
from pathlib import Path
import unittest

from reverse_coding import (affine, digit_parts, phase_probabilities, prefix,
                            primes_below, report, reverse_edges, reverse_weight,
                            word_from_endpoint, words)


def phase_by_residue_dp(cutoff, p):
    # At digit a unselected and selected extensions have integer weights a and 1.
    states = {(False, 0): 1}
    for a in range(1, cutoff):
        new = defaultdict(int)
        for (forced, phase), amount in states.items():
            new[forced, phase] += a*amount
            new[forced or a % p == 0, (1-a*phase) % p] += amount
        states = new
    return Fraction(states.get((True, 0), 0), factorial(cutoff))


class ReverseCoding(unittest.TestCase):
    def test_affine_cylinders_exactly_invert_positive_endpoints(self):
        for n in range(2, 65):
            for cutoff in range(2, 9):
                observed = defaultdict(list)
                for b in range(1, n+1):
                    word, states = prefix(n, b, cutoff)
                    if states[-1]:
                        observed[word].append((b, states[-1]))
                for word in words(cutoff):
                    expected = []
                    for r in range(1, n//cutoff+1):
                        b = word_from_endpoint(n, word, r)
                        if b is not None:
                            expected.append((b, r))
                    self.assertEqual(observed[word], sorted(expected))
                    self.assertLessEqual(abs(len(expected)-Fraction(n, cutoff*prod(word))), 2)

    def test_forced_prime_recurrence_and_word_sum(self):
        for cutoff in range(2, 14):
            for p, probability in phase_probabilities(cutoff).items():
                self.assertEqual(probability, phase_by_residue_dp(cutoff, p))
        for p in primes_below(80):
            for cutoff in (32, 80, 128):
                self.assertLessEqual(p*phase_by_residue_dp(cutoff, p), 8)

    def test_digit_factorization_and_reverse_mass(self):
        for n in range(2, 128):
            cutoff = 33
            by_remainder = defaultdict(list)
            for m in range(1, n+1):
                digit, r = divmod(n, m)
                if not r or digit >= cutoff:
                    continue
                s, d, t = digit_parts(n, digit)
                self.assertEqual(s*d*t, digit)
                self.assertEqual(gcd(n, d*t), 1)
                self.assertTrue(all(n % p == 0 for p in primes_below(s+1) if s % p == 0))
                self.assertFalse(any(d % (j*j) == 0 for j in range(2, d+1)))
                self.assertEqual((n-r) % d, 0)
                by_remainder[r].append((m, digit))
            for r in range(1, n):
                self.assertEqual(sorted(reverse_edges(n, cutoff, r)), by_remainder[r])
                mass = sum(reverse_weight(n, cutoff, r, a) for _, a in by_remainder[r])
                self.assertLessEqual(mass, 1)

    def test_forced_and_free_progressions(self):
        cases = set()
        # On the odd grid 32749, prefix (2, 3) forces an even remainder
        # before 4. The full word (2, 3, 4) still satisfies the size cutoff.
        for n in (4096, 4800, 5003, 8000, 32749):
            cutoff = 7
            groups = defaultdict(list)
            for b in range(1, n+1):
                word, states = prefix(n, b, cutoff)
                if states[-1] and prod(word)*cutoff**3 <= n:
                    groups[word].append(states)
            for word, paths in groups.items():
                self.assertGreaterEqual(len(paths), cutoff**2-2)
                for i in range(len(word)):
                    product, phase = affine(word[:i])
                    for p in primes_below(cutoff):
                        if n % p == 0:
                            continue
                        count = sum(row[i] % p == 0 for row in paths)
                        if product % p:
                            cases.add('free')
                            self.assertLessEqual(abs(p*count-len(paths)), p)
                        else:
                            cases.add('forced' if phase % p == 0 else 'excluded')
                            self.assertEqual(count, len(paths) if phase % p == 0 else 0)
        self.assertEqual(cases, {'free', 'forced', 'excluded'})

    def test_saved_exact_checks(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/reverse_coding.json').read_text())
        self.assertEqual(report(), saved)


if __name__ == '__main__':
    unittest.main()
