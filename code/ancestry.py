"""Finite integer checks for consecutive inverse steps in research/drafts/sections/ancestry.tex."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb, gcd, isqrt, prod


def divisors(m):
    small = [d for d in range(1, isqrt(m)+1) if m % d == 0]
    return small + [m//d for d in reversed(small) if d*d != m]


def primes(top):
    return [x for x in range(2, top+1) if all(x % p for p in range(2, isqrt(x)+1))]


def predecessors(n, s):
    """Yield all predecessors together with the original gcd."""
    if s == n:
        return
    d = gcd(n, s)
    m = (n-s)//d
    for e in divisors(d):
        for z in divisors(m):
            if gcd(z, n//e) == 1 and e*z > s:
                yield e*z, e


def decode(a, m, side, z, d):
    """Recover a divisor from the side, the reduced divisor and the modulus."""
    if side == 0:
        f = (a*pow(z, -1, d)) % d
        return z*f
    f = (m//z * pow(a, -1, d)) % d
    return m//(z*f)


def packing(a, m, low, high, limit, b, h, k):
    """Check the deletion inequality, restricting x to x<a and gcd(x,a)=1."""
    trial = [p for p in primes(limit) if m % p == 0]
    moduli = [p for p in primes(high) if p >= low]
    r2 = (len(trial)+1)//2
    assert 0 < k <= r2 and 0 < h <= b and limit**k < low**h
    records = set()
    counts = [0, 0]
    overlap = 0
    valid = 0
    divs = divisors(m)
    for x in divs:
        if x >= a or gcd(x, a) != 1:
            continue
        choices = [p for p in moduli if (a-x) % p == 0]
        if len(choices) < b:
            continue
        valid += 1
        side = int(sum(x % p == 0 for p in trial) < r2)
        y = m//x if side else x
        small = [p for p in trial if y % p == 0]
        assert len(small) >= r2
        for q in combinations(choices, h):
            d = prod(q)
            for t in combinations(small, k):
                z = y//prod(t)
                assert decode(a, m, side, z, d) == x
                key = (side, z, d)
                assert key not in records
                records.add(key)
                counts[side] += 1
                overlap += gcd(m, d) > 1
    capacity = 2*len(divs)*comb(len(moduli), h)
    required = comb(b, h)*comb(r2, k)
    assert valid*required <= len(records) <= capacity
    return dict(a=a, m=m, low=low, high=high, p=limit, b=b, h=h, k=k,
                divisors=len(divs), eligible=valid, bound=str(Fraction(capacity, required)),
                encodings=counts, shared_prime=overlap)


def by_depth(n):
    """All positive starts arranged by their distance to zero in the inverse tree."""
    levels = []
    frontier = [(0, (n,))]
    while frontier:
        next_ = [(x, (e,) + chain)
                 for s, chain in frontier for x, e in predecessors(n, s)]
        if next_:
            levels.append(dict(starts=len(next_), chains=len(Counter(row[1] for row in next_))))
        frontier = next_
    assert sum(line['starts'] for line in levels) == n
    return dict(n=n, levels=levels)


def report():
    fixtures = [(30061, 30030, 17, 18, 13, 1, 1, 1),
                (30047, 30030, 5, 61, 13, 2, 2, 1),
                (510581, 510510, 19, 23, 17, 2, 2, 2),
                (200003, 180180, 11, 67, 13, 2, 2, 1),
                (15017, 30030, 7, 67, 13, 2, 2, 1)]
    return dict(packing=[packing(*args) for args in fixtures],
                counts=[by_depth(n) for n in (1009, 1024, 4320, 15120, 30030)])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
