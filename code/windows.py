"""Exact comparisons for the overlapping intervals in research/drafts/sections/windows.tex.

At small cutoffs use either all words or a qualitative restriction.  The
conditional probabilities and density comparisons are rational.  The
asymptotic sizes of the intervals are not modeled by these examples.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import gcd, lcm, prod

from group_count import guard, odd, prime_parts
from reverse_coding import affine, prefix


def subsets(lo, hi):
    for size in range(hi-lo+1):
        yield from combinations(range(lo, hi), size)


def valuation(word):
    p = prod(word)
    return (p & -p).bit_length()-1


@lru_cache(None)
def period_phase(word):
    p, c = affine(word)
    return odd(p), c


def kernel(left, right):
    p, c = period_phase(left)
    q, d = period_phase(right)
    g = gcd(p, q)
    return g if (c-d) % g == 0 else 0


def density(word, x):
    p, c = period_phase(word)
    return p if (x-c) % p == 0 else 0


def direct_pair(left, right, z):
    """Compute J0 from the gcd and from (u,v) by counting input residues."""
    a, b = left[-1], right[-1]
    assert a > b

    def small(word):
        return prod(odd(prime_parts(n, z)[0]) for n in word)

    g = gcd(a, b)
    large = prod(prime_parts(g, z)[1])
    shared = gcd(small(left), small(right))
    expected = large*shared if (affine(left)[1]-affine(right)[1]) % shared == 0 else 0
    u, v = a//g, b//g
    d = small(right[:-1])
    h = gcd(u, d)
    m = small((v,))*d//h
    e = affine(right[:-1])[1]
    y = [x for x in range(m) if (u*x-v*e) % (h*m) == 0]
    assert len(y) == int(e % h == 0)
    if y:
        common = gcd(y[0]-1, m)
        assert gcd(common, v) == 1 and (u-v*e) % (h*common) == 0
    hits = 0
    for x in range(m):
        for t in left[:-1]:
            x = (1-t*x) % m
        hits += x in y
    assert expected == odd(g)*h*hits
    return expected


def marked_terms(lo, reset, hi, accept):
    terms = defaultdict(Counter)
    for w in subsets(lo, hi):
        if accept(w):
            star = tuple(a for a in w if a >= reset)
            mass = Fraction(lo, hi*prod(w))
            row = terms[valuation(w)]
            row[w] += mass
            row[star] -= mass
    return {j: {w: p for w, p in row.items() if p} for j, row in terms.items()}


def energies(lo, reset, hi, accept=lambda w: True):
    """Independently sum a marked square by pairs and by residues."""
    terms = marked_terms(lo, reset, hi, accept)
    per_mark = {}
    total = Fraction()
    for j, row in sorted(terms.items()):
        period = lcm(*(period_phase(w)[0] for w in row))
        size = lcm(*(p.denominator for p in row.values()))
        coeff = {w: int(size*p) for w, p in row.items()}
        pair = sum(p*q*kernel(left, right)
                   for left, p in coeff.items() for right, q in coeff.items())
        vector = [0]*period
        for w, p in coeff.items():
            step, c = period_phase(w)
            for x in range(c % step, period, step):
                vector[x] += p*step
        assert sum(vector) == 0
        assert sum(x*x for x in vector) == pair*period
        total += Fraction(pair, size*size)
        per_mark[str(j)] = dict(period=period, energy=str(Fraction(pair, size*size)))
    return dict(cutoffs=[lo, reset, hi], marks=per_mark, total=str(total))


def odd_grid(n, cutoff):
    return range(1, (n-1)//cutoff+1, 2)


def literal_law(n, lo, reset, hi, restart, accept):
    result = defaultdict(Fraction)
    old_words = subsets(lo, reset) if restart else [()]
    for old in old_words:
        old_probability = Fraction(lo, reset*prod(old)) if restart else Fraction(1)
        den = n >> valuation(old)
        h = reset if restart else lo
        for x in odd_grid(den, h):
            word, states = prefix(den, x, hi)
            if states[-1] == 0 or not accept(old+word):
                continue
            j = valuation(old+word)
            step = valuation(word)
            t = states[-1] >> step
            assert t % 2 and t << step == states[-1]
            assert hi*t < n >> j  # the chosen powers are large enough
            result[j, t] += old_probability*Fraction(2*h, den)
    return dict(result)


def grid_comparison(k, lo, reset, hi, accept=lambda w: True):
    """Use the normalization 2H/n' in the finite contrast identity."""
    n = 1 << k
    assert n >> valuation(tuple(range(lo, hi))) > hi
    actual = literal_law(n, lo, reset, hi, False, accept)
    fresh = literal_law(n, lo, reset, hi, True, accept)
    terms = marked_terms(lo, reset, hi, accept)
    discrepancy = Fraction()
    square = Fraction()
    cells = 0
    checked = set()
    for j, row in terms.items():
        den = n >> j
        size = lcm(*(p.denominator for p in row.values()))
        coeff = {w: int(size*p) for w, p in row.items()}
        modulo = lcm(*(period_phase(w)[0] for w in row))
        inverse = pow(den, -1, modulo)
        weight = Fraction(2*hi, den)
        for t in odd_grid(den, hi):
            key = (j, t)
            checked.add(key)
            x = inverse*t % modulo
            test = Fraction(sum(p*density(w, x) for w, p in coeff.items()), size)
            difference = actual.get(key, 0)-fresh.get(key, 0)
            assert test*weight == difference, (key, test, difference)
            cells += int(bool(difference))
            discrepancy += abs(difference)
            square += weight*test**2
    assert checked.issuperset(actual) and checked.issuperset(fresh)
    return dict(k=k, cutoffs=[lo, reset, hi], cells=len(checked), nonzero=cells,
                l1=str(discrepancy), finite_energy=str(square))


def report():
    return dict(
        scope="Exact small identities, with grid masses 2H/n' and qualitative word restrictions.",
        unrestricted=energies(3, 5, 10),
        guarded=energies(3, 5, 10, lambda w: guard(w, 3)),
        grid=grid_comparison(14, 3, 5, 10),
        guarded_grid=grid_comparison(14, 3, 5, 10, lambda w: guard(w, 3)),
    )


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
