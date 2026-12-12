"""Exact finite checks for the dyadic weighted reverse argument.

The small choices of z and cap exercise the combinatorics, including
nontrivial ties and fallbacks. They do not approximate asymptotic cutoffs.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import comb, gcd, prod

from reverse_coding import digit_parts, primes_below, reverse_edges


def upper_count(y, cap):
    return sum(comb(y, j) for j in range(min(y, cap)+1))


def bonferroni(y, cap):
    return sum(Fraction(comb(y, j)*(-1)**j, 1 << j)
               for j in range(min(y, 10*cap)+1))


@lru_cache(None)
def small_primes(z):
    return tuple(p for p in primes_below(z+1) if p != 2)


def omega_z(n, z):
    return sum(n % p == 0 for p in small_primes(z))


@lru_cache(None)
def pairs(z, cap):
    primes = small_primes(z)
    values = [prod(s) for j in range(min(len(primes), cap)+1)
              for s in combinations(primes, j)]
    return tuple((u, v) for u in values for v in values
                 if u != v and v < 2*u and u < 2*v and gcd(u, v) == 1)


def off_diagonal(n, a, m, z, cap):
    """Return Z, as defined before the off-diagonal estimate."""
    total = 0
    for u, v in pairs(z, cap):
        if a % u == 0 and m % v == 0:
            total += upper_count(omega_z(n-u*(m//v), z), cap)
    return total * bonferroni(omega_z(a*m, z), cap)


@lru_cache(None)
def metadata(n, a, z):
    s, d, t = digit_parts(n, a)
    large = tuple(p for p in primes_below(a+1) if p > z and d % p == 0)
    return s, t, large


def reverse_options(n, r, bound, z, cap):
    """Return all valid edges with exact weights and group statistics."""
    assert n > 1 and n & (n-1) == 0 and cap > 0
    groups = defaultdict(list)
    edges = {}
    h = bound.bit_length()-1
    for m, a in reverse_edges(n, bound, r):
        j = a.bit_length()-1
        level = 1 << j
        reserve = Fraction(1, 1 << (h-j+2))
        if omega_z(a, z) > cap:
            edges[a] = (reserve/level, 0, 0)
            continue
        s, t, large = metadata(n, a, z)
        groups[j, s, t, large].append((a, m, upper_count(omega_z(n-m, z), cap)))
    for (j, s, t, large), group in groups.items():
        eligible = tuple(p for p in primes_below(2 << j)
                         if p > z and p != 2 and (n-r) % p == 0)
        assert set(large) <= set(eligible)
        reserve = Fraction(1, 1 << (h-j+2))
        common = reserve / (4*s*s*t*t*(1 << len(eligible)))
        normalizer = sum(w for _, _, w in group)
        for a, m, w in group:
            y1 = omega_z(n-r, z)
            if len(group) > 1:
                assert normalizer-w <= (1 << y1)*off_diagonal(n, a, m, z, cap)
            assert w >= 1 << min(cap, omega_z(n-m, z))
            edges[a] = (common*w/normalizer, len(group), normalizer-w)
    assert sum((w for w, _, _ in edges.values()), Fraction()) <= 1
    return edges


def grid_report(k, bound, z, cap):
    n = 1 << k
    observed = Counter()
    largest = Fraction()
    example = None
    for r in range(1, (n+1)//2):
        edges = reverse_options(n, r, bound, z, cap)
        largest = max(largest, sum((w for w, _, _ in edges.values()), Fraction()))
        for a, (_, size, rest) in edges.items():
            observed[size] += 1
            if size > 1 and (example is None or size > example['count']):
                example = dict(endpoint=r, digit=a, count=size, other_weight=rest)
    return dict(k=k, bound=bound, z=z, cap=cap, largest_sum=str(largest),
                fallback=observed[0], group_sizes={str(i): observed[i]
                                                 for i in sorted(observed) if i},
                largest_tie=example)


@lru_cache(None)
def stationary_weights(p):
    """Local law modulo p^2 as integer weights normalized by p^2*(p+1)."""
    return tuple(p+(p-1)*int(x % p == 1)+p*int(x == 1) for x in range(p*p))


def local_table(p, u, v):
    """Joint masses of (I,I') restricted to E_uv, in the comparison law."""
    assert gcd(u, v) == 1 and u % (p*p) and v % (p*p)
    raw = Counter()
    for x, weight in enumerate(stationary_weights(p)):
        if v % p == 0 and x % p:
            continue
        for a in range(p):
            if u % p == 0 and a:
                continue
            first = int(a*x % p == 0)
            if v % p == 0:
                second = int((u*(x//p)-v//p) % p == 0)
            else:
                second = int((u*x-v) % p == 0)
            raw[first, second] += weight
    return {key: Fraction(count, p**3*(p+1)) for key, count in raw.items()}


def local_report(p, u, v):
    table = local_table(p, u, v)
    event = sum(table.values())
    assert event == Fraction(1, (p if u % p == 0 else 1)*(p+1 if v % p == 0 else 1))
    moment = sum(mass*Fraction(1 << j, 1 << i) for (i, j), mass in table.items()) / event
    bound = Fraction(1, 2 if u*v % p == 0 else 1)
    if v*(u-v) % p == 0:
        bound *= Fraction(p+1, p)
    assert moment <= bound
    return dict(p=p, u=u, v=v, event=str(event), moment=str(moment),
                upper=str(bound), restricted_joint={f'{i}{j}': str(mass)
                                                     for (i, j), mass in sorted(table.items())})


def report():
    return dict(scope='Exact finite checks with small test parameters only.',
                grids=[grid_report(*args) for args in
                       ((8, 8, 7, 1), (12, 45, 13, 1), (15, 80, 17, 2),
                        (17, 128, 23, 3))],
                prime_cases=[local_report(p, 7, 13) for p in (3, 5, 7, 11, 13)])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
