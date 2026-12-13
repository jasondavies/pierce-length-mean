"""Exact checks for shifts of the denominator and for prescribed factors.

Generate the data with python3 -B code/sparse_grids.py > data/sparse_grids.json
from the repository root. Small fixed thresholds exercise both collision cases.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import ceil, gcd

from average import unroll


def lattice_image(q, e, r, x):
    """The lattice vector (z,h) corresponding to (n,x)=(e r,x)."""
    z = e*r-q*x
    return z, x-z


def slow_triples(n, a, t):
    """All x in [a,2a) with three drops at most a/t, enumerated by quotient."""
    hmax = a//t
    for b in range(n//(2*a)+1, (n+hmax)//a+1):
        lo = max(a, n//b+1)
        hi = min(2*a-1, (n+hmax)//b)
        for x in range(lo, hi+1):
            q, states = unroll(n, x, 3)
            if len(q) < 3:
                continue
            h, v, w = (r-s for r, s in zip(states, states[1:]))
            if max(h, v, w) > hmax:
                continue
            assert b == q[0]+1 and b*x == n+h
            assert q[0]*h == (q[1]-q[0])*states[1]-v
            yield x, (n, q, states, (h, v, w))


def check_collision(x, left, right, t):
    """Return the first possibly different digit, checking the exact errors."""
    n, (q, b, c), (_, y, z, _), (h, v, w) = left
    nn, (qq, bb, cc), (_, yy, zz, _), (hh, vv, ww) = right
    j = nn-n
    assert j != 0 and qq == q and yy == y+j and hh == h-j
    assert vv-v == (bb-b)*yy+b*j
    if b != bb:
        # with the candidate integer b-bb, use exact cross multiplication
        assert abs(j*n-(b-bb)*x*x)*t <= 16*abs(j)*n
        return 2
    assert zz == z-(b-1)*j
    assert ww-w == (cc-c)*zz-(b*c+b-c)*j
    assert abs(j*n*n-(cc-c)*x**3)*t <= 64*abs(j)*n*n
    return 3


def grid_counts(lo, hi, a, t, width, e):
    assert width <= a//t and t >= 4
    rows = defaultdict(list)
    count = primitive = multiples = 0
    for n in range(lo, hi):
        for x, row in slow_triples(n, a, t):
            count += 1
            rows[(n-lo)//width, x].append(row)
            if n % e == 0:
                multiples += 1
                q = row[1][0]
                z, h = lattice_image(q, e, n//e, x)
                assert (z, h) == (row[2][1], row[3][0])
                assert (q+1)*z+q*h == n
                if gcd(n, x) == 1:
                    primitive += 1
                    assert gcd(n//e, x) == gcd(z, h) == 1
    unique = shared = diff = equal = 0
    for (window, x), group in rows.items():
        assert len({row[0] for row in group}) == len(group)
        if len(group) == 1:
            unique += 1
            m = group[0][0]+group[0][3][0]
            start = lo+window*width
            assert m % x == 0 and start < m < start+width+a//t
            continue
        shared += len(group)
        for left, right in combinations(group, 2):
            digit = check_collision(x, left, right, t)
            assert check_collision(x, right, left, t) == digit
            diff += digit == 2
            equal += digit == 3
    assert count == unique+shared and shared <= 2*(diff+equal)
    return dict(lo=lo, hi_exclusive=hi, A=a, T=t, width=width, E=e, runs=count,
                singleton_runs=unique, shared_runs=shared, pairs_different_q2=diff,
                pairs_equal_q2=equal, runs_at_multiples=multiples,
                primitive_runs_at_multiples=primitive)


def exponent_checks():
    """Rational test points including equality in the short interval estimate."""
    out = []
    for i in (1, 2, 3, 5, 10, 20):
        root = Fraction(i, 120)
        d = root**2
        kappa = root+2*d
        t = Fraction(1, 4)-d
        for w in (-2*d, 0, root):
            a = Fraction(1, 2)+w
            b = w+Fraction(1, 8)-d
            h = a-t
            u = 1-2*a
            v = a*(1-a)
            assert a >= 2*t and Fraction(1, 12) <= h and 0 < b <= h
            assert 2*b+u+v-t <= t
            assert 2-3*a >= 0 and 2-3*a-2*(t+u)+v-t <= t
            assert h-kappa <= t and h-b <= t
        rho = Fraction(i, 200)
        k = ceil(2/rho)
        assert k*rho/4-Fraction(27, 100) >= Fraction(1, 5)
        assert Fraction(23, 100)-rho/8 >= Fraction(1, 5)
        derivative = min(Fraction(1, 5), rho/4, Fraction(2, 5*k))/(k*(k-1))
        assert derivative >= rho**3/100
        out.append(dict(delta=str(d), kappa=str(kappa), t=str(t),
                        rho=str(rho), order=k, derivative_saving=str(derivative)))
    return out


def report():
    return dict(exponents=exponent_checks(), grids=[grid_counts(*args) for args in (
        (1024, 2048, 32, 4, 8, 5),
        (4096, 8192, 64, 6, 8, 7),
        (16384, 20480, 512, 4, 20, 19),
        (65536, 69632, 2048, 6, 24, 23))])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
