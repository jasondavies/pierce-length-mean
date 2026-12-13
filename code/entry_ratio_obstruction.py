"""Exact CRT witnesses for unbounded discounted visit-to-entry ratios.

This concerns individual states at z=1/2, not the summed level-entry criterion.
"""
from collections import Counter
from fractions import Fraction
from math import prod
import json

from ancestor_averages import entry_polynomial, evaluate_half
from level_blocks import AncestorPolynomials


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, int(p**0.5)+1))]


def construction(engine, q, unit=1):
    small = engine.moduli[q//2]
    large_primes = [p for p in primes_below(q) if p > q//2]
    large_product = prod(large_primes)
    complement = large_product*(unit*pow(large_product, -1, small) % small)
    residue = (1-complement) % engine.moduli[q]
    return small, large_primes, complement, residue


def powers_only(h):
    return 2*prod(1+Fraction(1, 1 << v) for v in range(1, h))


def pair(x):
    return dict(numerator=x.numerator, denominator=x.denominator)


def certificate(h):
    q = 1 << h
    engine = AncestorPolynomials(q)
    small, primes, complement, residue = construction(engine, q)
    full = engine.count(q, residue)
    entry = entry_polynomial(engine, q, residue)
    f, a = evaluate_half(full), evaluate_half(entry)
    special_entry = 1+sum((evaluate_half(engine.count(1 << v,
                           pow(1 << v, -1, engine.moduli[1 << v])))/(1 << v)
                           for v in range(1, h)), Fraction())
    assert a == special_entry
    explicit_bound = 1+(1+len(primes)*powers_only(h))/a
    assert f/a >= explicit_bound
    density = prod((1-Fraction(1, p) for p in primes_below(q//2) if p > 2),
                   start=Fraction(1))
    existential_bound = 1+(1+len(primes)*powers_only(h))/(1+(h-1)/density)
    modulus = engine.moduli[q]
    k = (4*modulus*q*(q+1)).bit_length()
    n = 1 << k
    mu = residue*n % modulus
    if mu % 2 == 0:
        mu += modulus
    mu += ((n//q-mu)//(2*modulus))*(2*modulus)
    assert 1 < mu < n and mu % 2 and n//mu == q
    assert mu*pow(n, -1, modulus) % modulus == residue
    return dict(h=h, quotient=q, small_modulus=small, large_primes=primes,
                complement=complement, residue=residue, modulus=modulus,
                exponent=k, odd_numerator=mu,
                ancestor_polynomial=full, entry_polynomial=entry,
                discounted_visits=pair(f), discounted_entries=pair(a),
                ratio=pair(f/a), ratio_decimal=float(f/a),
                explicit_ratio_lower_bound=pair(explicit_bound),
                existential_maximum_lower_bound=pair(existential_bound),
                total_ancestors=sum(full))


def direct_inverse_polynomials(k, mu):
    """Enumerate actual dyadic ancestors without residue reductions or caching."""
    visits, entries = Counter(), Counter()
    stack = [(k, mu, True, True)]
    seen = set()
    while stack:
        h, numerator, is_entry, is_root = stack.pop()
        assert (h, numerator) not in seen
        seen.add((h, numerator))
        visits[h-k] += 1
        if is_entry:
            entries[h-k] += 1
        n = 1 << h
        q = n//numerator
        for a in range(1, q):
            v = (a & -a).bit_length()-1
            u = a >> v
            if (n-numerator) % u:
                continue
            parent = (n-numerator)//u
            assert (1 << (h+v))//parent == a
            stack.append((h+v, parent, a % 2 == 0 if is_root else is_entry, False))
    def coefficients(counts):
        return tuple(counts[j] for j in range(max(counts)+1))
    return coefficients(visits), coefficients(entries)


def certificates():
    return [certificate(h) for h in range(3, 8)]


if __name__ == '__main__':
    print(json.dumps(certificates(), indent=2))
