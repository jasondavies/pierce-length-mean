"""Exact first-tail obstruction to a metric stochastic block comparison.

All counts use integer arithmetic. Bounds on log(2) are rational and include
an explicit remainder. No numerical approximation determines an inequality.
"""
from fractions import Fraction
from math import isqrt
import json


def divisor_sum(n):
    """Sum_{m<=n} floor(n/m), by the Dirichlet hyperbola identity."""
    if n < 0:
        raise ValueError('expected nonnegative n')
    root = isqrt(n)
    return 2*sum(n//m for m in range(1, root+1))-root*root


def odd_quotient_count(n):
    """Count odd m<=n with floor(n/m) odd, by grouping large m."""
    root = isqrt(n)
    count = sum((n//m) % 2 for m in range(1, root+1, 2))
    for q in range(1, n//(root+1)+1, 2):
        lo, hi = max(root, n//(q+1)), n//q
        count += (hi+1)//2-(lo+1)//2
    return count


def factor_trial(n):
    result = []
    p = 2
    while p*p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            result.append((p, exponent))
        p = 3 if p == 2 else p+2
    if n > 1:
        result.append((n, 1))
    return result


def log_two_bounds(terms=12):
    if terms < 1:
        raise ValueError('expected at least one term')
    lower = sum((Fraction(2, (2*j+1)*3**(2*j+1)) for j in range(terms)), Fraction())
    error = Fraction(9, 4*(2*terms+1)*3**(2*terms+1))
    return lower, lower+error


def certificate(k=28):
    if not 2 <= k <= 40:
        raise ValueError('implemented certificate range is 2..40')
    n = 1 << k
    ds = [divisor_sum(n >> j) for j in range(3)]
    odd = ds[0]-3*ds[1]+2*ds[2]
    assert odd == odd_quotient_count(n)
    factors = factor_trial(n-1)
    tau = 1
    product = 1
    for p, e in factors:
        tau *= e+1
        product *= p**e
    assert product == n-1
    tail_count = odd-tau+1
    entries = n//2-1
    tail = Fraction(tail_count, entries)
    lower, upper = log_two_bounds()
    def pair(x):
        return dict(numerator=x.numerator, denominator=x.denominator)
    return dict(level=k, original_exponent=k, entries=entries,
                divisor_sums=ds, odd_first_quotients=odd,
                mersenne_factorization=factors, mersenne_divisor_count=tau,
                blocks_longer_than_one=tail_count, first_tail=pair(tail),
                metric_first_tail_lower=pair(lower), metric_first_tail_upper=pair(upper),
                certified_excess_lower=pair(tail-upper))


if __name__ == '__main__':
    result = certificate()
    assert Fraction(**result['certified_excess_lower']) > Fraction(1, 1000000)
    print(json.dumps(result, indent=2))
