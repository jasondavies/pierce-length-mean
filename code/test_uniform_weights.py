"""Integer and rational checks of the weights in Sections 4 and 6.

A monomial with exponent vector v stands for the character of the torus
with frequency v. Coefficient extraction and averaging are done exactly.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, prod
import unittest

from test_uniform_phases import divisors, units
from uniform_mean import word_record, words


def vp(n, p):
    assert n > 0 and p > 1
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


@lru_cache(None)
def primes(n):
    return tuple(p for p in divisors(n) if len(divisors(p)) == 2)


def mu(n):
    return 0 if any(n % (p*p) == 0 for p in primes(n)) else (-1)**len(primes(n))


def physical(n, m, edges):
    """Stop just before the first digit >= X, including early terminations."""
    selected = []
    while m and n//m < edges[-1]:
        a, m = divmod(n, m)
        selected.append(a)
    return word_record(selected, edges), prod(selected)


def expand_gcd(M, b, W):
    """From the weighted laws W at M recover the gcd with M*b.

    W is indexed by the record and the frequency of a monomial.
    A test with frequency None keeps all values in that coordinate.
    """
    out = Counter()
    for (record, G), polynomial in W.items():
        choices = []
        for p in primes(b):
            a, e = vp(M, p), vp(b, p)
            if vp(G, p) < a:
                choices.append([(1, None, 1)])
                continue
            terms = [(p**i, a+i, 1) for i in range(e)]
            terms.append((p**e, None, 1))
            terms.extend((p**e, a+i, -1) for i in range(e))
            choices.append(terms)
        assert prod(map(len, choices)) <= len(divisors(b*b))
        for test in product(*choices):
            factor = G*prod(term[0] for term in test)
            sign = prod(term[2] for term in test)
            out[record, factor] += sign*sum(
                val for freq, val in polynomial.items()
                if all(term[1] is None or term[1] == freq[i]
                       for i, term in enumerate(test)))
    return out


def subgrid(M, b, edges, model=False):
    weights = {}
    if model:
        trials = ((word_record(w, edges), prod(w), Q(1, edges[-1]*prod(w)))
                  for w in words(edges))
    else:
        trials = ((*physical(M, m, edges), Q(1, M)) for m in range(1, M+1))
    for record, P, prob in trials:
        freq = tuple(vp(P, p) for p in primes(b))
        weights.setdefault((record, gcd(M, P)), Counter())[freq] += prob
    return expand_gcd(M, b, weights)


def sieve_expansion(N, n, h, d, g, start, stop):
    """Check the harmonic sum before truncation, as a polynomial in omega(p)."""
    m = d//g
    assert n % h == 0 and gcd(d, n//h) == gcd(m, n) == 1
    ps = primes(N)
    freq = lambda a: tuple(vp(a, p) for p in ps)
    direct = Counter()
    for a in range(start, stop):
        if gcd(a, n) == h and gcd(a, d) == gcd(a//h, d) == g:
            direct[a//(h*g) % m, freq(a)] += Q(1, a)
    expanded = Counter()
    for t in range(1, (stop-1)//(h*g)+1):
        if gcd(t, m) > 1 or any(N % p for p in primes(t)):
            continue
        # Dirichlet convolution c = mu * F.
        for r in divisors(t):
            if gcd(r, n//h) > 1 or mu(t//r) == 0:
                continue
            for k in range(t, (stop-1)//(h*g)+1, t):
                a = h*g*k
                if a >= start and gcd(k, m) == 1:
                    expanded[k % m, freq(h*g*r)] += Q(mu(t//r), a)
    return direct, expanded


class WeightTests(unittest.TestCase):
    def test_sieve(self):
        for N, n in ((30, 6), (60, 12), (72, 18), (84, 7), (2310, 30)):
            for h in divisors(n):
                for d in range(1, 16):
                    if gcd(d, n//h) > 1:
                        continue
                    for g in divisors(d):
                        if gcd(d//g, n) > 1:
                            continue
                        args = N, n, h, d, g, 17, 159
                        direct, expanded = sieve_expansion(*args)
                        self.assertEqual(direct, expanded, args)
                        self.assertTrue(all(v in units(d//g) for v, _ in direct))

    def test_complement(self):
        # All clipped exponents, including exact and saturated tests,
        # both below and at the valuation of the smaller denominator.
        for M, b in ((1, 12), (6, 12), (12, 90), (18, 14), (30, 60)):
            for exps in product(*(range(vp(M*b, p)+3) for p in primes(b))):
                P = prod(p**e for p, e in zip(primes(b), exps))
                W = {((), gcd(P, M)): Counter({exps: 1})}
                self.assertEqual(expand_gcd(M, b, W), Counter({((), gcd(P, M*b)): 1}))

    def test_original_gcd(self):
        for N in (8, 24, 36, 42, 72, 270, 360):
            edges = (1, 2, 4, 7, 10)
            law = subgrid(N, 1, edges, model=True)
            for b in divisors(N):
                self.assertEqual(law, subgrid(N//b, b, edges, model=True))

    def test_mobius(self):
        for N in (*range(1, 80), 120, 216, 360, 420, 576, 840, 1728):
            for edges in ((1, 2, 4, 7), (1, 3, 8, 16, 30)):
                direct, reconstructed = Counter(), Counter()
                for m in range(1, N+1):
                    record, P = physical(N, m, edges)
                    direct[gcd(m, N), record, gcd(N, P)] += Q(1, N)
                laws = {b: subgrid(N//b, b, edges) for b in divisors(N)}
                for h in divisors(N):
                    for d in divisors(N//h):
                        for (record, G), weight in laws[h*d].items():
                            reconstructed[h, record, G] += Q(mu(d), h*d)*weight
                self.assertEqual(direct, reconstructed, (N, edges))


if __name__ == '__main__':
    unittest.main()
