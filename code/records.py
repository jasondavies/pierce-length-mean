"""Exact checks for grouped histories of removed factors (research/drafts/sections/records.tex)."""
from collections import Counter
from fractions import Fraction
import json
from math import comb, gcd, prod

from reverse_coding import prefix, primes_below, words
from tuned_samples import tuned


def valuation(h, p):
    e = 0
    while h % p == 0:
        h //= p
        e += 1
    return e


def factors(n, digits):
    hs = []
    for a in digits:
        h = gcd(n, a)
        n //= h
        hs.append(h)
    return tuple(hs)


def compress(hs, sizes):
    """One list of total exponents per prime, aligned from position one."""
    return tuple(tuple(sum(valuation(h, p) for h in hs[i:i+k])
                       for i in range(0, len(hs), k)) for p, k in sizes)


def possibilities(grouped, sizes, length):
    return prod(comb(e+r-1, r-1)
                for totals, (_, k) in zip(grouped, sizes)
                for j, e in enumerate(totals)
                for r in (min(k, length-j*k),))


def make_record(hs, early, sizes, endpoint):
    return (len(hs), prod(hs), early, prod(hs[:early]),
            compress(hs[early:], sizes), endpoint)


def physical_record(n, x, start, cutoff, sizes):
    digits, states = prefix(n, x, cutoff)
    hs = factors(n, digits)
    g = prod(hs)
    assert g == gcd(n, prod(digits))
    assert states[-1] % g == 0
    return make_record(hs, sum(a < start for a in digits), sizes, states[-1]//g)


def from_state(d, m, cutoff):
    hs = []
    while m and d//m < cutoff:
        a = d//m
        h = gcd(d, a)
        d, m = d//h, (d % m)//h
        hs.append(h)
    return tuple(hs), m


def grid(n, start, cutoff, sizes):
    counts = Counter(physical_record(n, x, start, cutoff, sizes)
                     for x in range(1, n+1))
    return {r: Fraction(v, n) for r, v in counts.items()}


def resampled(n, start, cut, cutoff, sizes):
    """Enumerate the independent selections, then an actual fresh grid.

    Aggregate prefixes with identical gain lists before following their tails.
    Include the empty-grid symbol None and use strict inequalities at the cut.
    """
    grouped = Counter()
    for digits in words(cut):
        hs = factors(n, digits)
        early = sum(a < start for a in digits)
        grouped[hs, early] += Fraction(1, cut*prod(digits))
    result = Counter()
    for (hs, early), weight in grouped.items():
        d = n//prod(hs)
        length = (d-1)//cut
        if not length:
            result[None] += weight
        else:
            atom = weight/length
            for m in range(1, length+1):
                tail, endpoint = from_state(d, m, cutoff)
                result[make_record(hs+tail, early, sizes, endpoint)] += atom
    return result


def distance(a, b):
    assert sum(a.values()) == sum(b.values()) == 1
    return sum(abs(a.get(r, 0)-b.get(r, 0)) for r in a.keys() | b.keys())/2


def marginal(a):
    result = Counter()
    for r, w in a.items():
        result[None if r is None else r[:-1]] += w
    return result


def case(y, start, cut, cutoff, ks):
    n = tuned(y)
    sizes = tuple(zip(primes_below(y+1), ks))
    assert len(sizes) == len(primes_below(y+1))
    a = grid(n, start, cutoff, sizes)
    b = resampled(n, start, cut, cutoff, sizes)
    return dict(y=y, n=n, start=start, cut=cut, cutoff=cutoff, sizes=list(ks),
                records=len(a), histogram=dict(Counter(str(int(n*w)) for w in a.values())),
                tv=str(distance(a, b)), tv_no_endpoint=str(distance(marginal(a), marginal(b))),
                empty=str(b[None]), mass_off_grid_support=str(sum(w for r, w in b.items() if r not in a)))


def report():
    return [case(y, 2, 7, 18, sizes)
            for y in (4, 5, 6) for pp in [primes_below(y+1)]
            for sizes in [(k,)*len(pp) for k in (1, 2, 3, 6)] + [tuple(range(1, len(pp)+1))]]


if __name__ == '__main__':
    print(json.dumps(report(), sort_keys=True, indent=2))
