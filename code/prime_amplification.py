"""Exact large-prime amplification of discounted and odd-only ancestors.

The asymptotic lower bounds are proved in the paper. Search selects explicit
witnesses, not maxima. The normalization for actual visits below is a lower
bound using only ancestors at the same denominator exponent.
"""
from fractions import Fraction
from math import prod
from random import Random
import json

from ancestor_averages import evaluate_half
from level_blocks import AncestorPolynomials


def primes_between(lower, upper):
    return [p for p in range(max(3, lower), upper, 1)
            if all(p % d for d in range(2, int(p**.5)+1))]


def odd_average(cutoff):
    return prod((Fraction(a+1, a) for a in range(1, cutoff, 2)), start=Fraction(1))


def pair(value):
    value = Fraction(value)
    return dict(numerator=value.numerator, denominator=value.denominator)


def certificate(q):
    if q not in (8, 16, 32, 64, 128, 256):
        raise ValueError('implemented witness range: 8,16,32,64,128,256')
    lower = q//2
    engine = AncestorPolynomials(q)
    modulus = engine.moduli[lower]
    primes = primes_between(lower, q)
    product = prod(primes)
    g_target = 1+len(primes)*odd_average(lower)
    f_target = 1+len(primes)*lower
    rng = Random(20261028+q)
    for trial in range(1, 1001):
        s = rng.randrange(modulus)
        children = [engine.count(lower, ((product//p)*s) % modulus) for p in primes]
        g_branch = 1+sum(poly[0] for poly in children)
        f_branch = 1+sum((evaluate_half(poly) for poly in children), Fraction())
        if g_branch >= g_target and f_branch >= f_target:
            break
    else:
        raise RuntimeError('fixed search budget did not find a simultaneous witness')
    root = 1-product*s
    polynomial = engine.count(q, root % engine.moduli[q])
    g_value = polynomial[0]
    f_value = evaluate_half(polynomial)
    assert g_value >= g_branch and f_value >= f_branch
    # Realize the same residue in the correct real quotient interval.
    period = engine.moduli[q]
    k = (4*period*q*(q+1)).bit_length()
    n = 1 << k
    a = root*n % period
    if a % 2 == 0:
        a += period
    mu = a+((n//q-a)//(2*period))*(2*period)
    assert 1 < mu < n and mu % 2 and n//mu == q
    assert mu*pow(n, -1, period) % period == root % period
    result = dict(quotient=q, lower_cutoff=lower, small_modulus=modulus,
                  primes=primes, prime_product=product, trials=trial, parameter=s, root=root,
                  odd_average=pair(odd_average(lower)),
                  odd_branch_average=pair(g_target), odd_branch_lower=g_branch,
                  odd_ancestor_count=g_value,
                  discounted_branch_average=pair(f_target), discounted_branch_lower=pair(f_branch),
                  discounted_ancestor_count=pair(f_value), ancestor_polynomial=polynomial,
                  exponent=k, odd_numerator=mu,
                  scaled_visit_probability_lower=pair(Fraction(mu*g_value, n)))
    engine.count.cache_clear()
    return result


def same_level_ancestors(k, mu):
    """Literal integer inverse trees; no residue classes or memoization."""
    n = 1 << k
    stack = [mu]
    seen = set()
    while stack:
        m = stack.pop()
        assert m not in seen
        seen.add(m)
        for a in range(1, n//m, 2):
            if (n-m) % a == 0:
                parent = (n-m)//a
                assert divmod(n, parent) == (a, m)
                stack.append(parent)
    return seen


def certificates():
    return [certificate(q) for q in (8, 16, 32, 64, 128, 256)]


if __name__ == '__main__':
    print(json.dumps(certificates(), indent=2))
