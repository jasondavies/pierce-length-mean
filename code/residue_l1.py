"""Finite identities and diagnostics for research/drafts/sections/residue-l1.tex.

All measures in this file are uniform residue measures. The finite trim
examples use very small primes so that complete periods can be enumerated.
"""
from fractions import Fraction
import json
from math import gcd, lcm, prod

from odd_visit_weights import OddVisitWeights
from residue_profile import limiting_profile, stationary_profile
from visit_spectral import valuation_weights
from windows import period_phase, subsets, valuation


def shifted_kernel(left, right, shift):
    """Integral of rho_left(x) times rho_right(2**shift x)."""
    if shift < 0:
        return shifted_kernel(right, left, -shift)
    p, a = period_phase(left)
    q, b = period_phase(right)
    common = gcd(p, q)
    return common if (pow(2, shift, common)*a-b) % common == 0 else 0


def marked_density(q, residue, exponent):
    """Evaluate f_{q,exponent} by explicit increasing digit sets."""
    count = 0
    for word in subsets(1, q):
        if valuation(word) == exponent:
            step, phase = period_phase(word)
            count += (residue-phase) % step == 0
    return Fraction(count, q*(1 << exponent))


def convolution_term(q, residue, v):
    cutoff = q >> v
    if cutoff < 1:
        raise ValueError("valuation outside the available range")
    return Fraction(cutoff << v, q)*sum(
        marked_density(cutoff, residue << v, v-h)/(1 << h)
        for h in range(v+1))


def trimmed_period(word, primes):
    """A period encodes both the affine image and every prefix test."""
    return period_phase(word)[0]*prod(primes)


def trimmed_density(word, primes, cap):
    """Push forward all inputs with no more than cap hits after each step."""
    period = trimmed_period(word, primes)
    masses = [0]*period
    for x in range(period):
        for a in word:
            x = (1-a*x) % period
            if sum((x-1) % p == 0 for p in primes) > cap:
                break
        else:
            masses[x] += 1
    return masses


def shifted_product(f, g, shift=0):
    if shift < 0:
        return shifted_product(g, f, -shift)
    n = lcm(len(f), len(g))
    return Fraction(sum(f[x % len(f)]*g[(x << shift) % len(g)]
                        for x in range(n)), n)


def shifted_stationary_error(q, modulus):
    h = stationary_profile(modulus)
    limit = limiting_profile(modulus)
    weights = valuation_weights(q, exact=True)
    total = sum(weights)
    projection = [sum(w*h[(x << v) % modulus] for v, w in enumerate(weights))
                  for x in range(modulus)]
    diff = [a-total*b for a, b in zip(projection, limit)]
    return shifted_product(diff, diff)


def examples():
    pairs = []
    primes = (3, 5, 7)
    for a, b in (((3,), (5,)), ((3, 4), (2, 6)), ((3, 5), (5, 6)),
                 ((3, 5, 6), (2, 3, 6))):
        f, g = [trimmed_density(w, primes, 1) for w in (a, b)]
        pairs.append(dict(left=a, right=b, primes=primes, cap=1,
                          kernels=[shifted_kernel(a, b, j) for j in range(5)],
                          trimmed=[str(shifted_product(f, g, j)) for j in range(5)]))
    full = []
    engine = OddVisitWeights(11)
    for q in range(3, 12):
        period = engine.periods[q]
        values = [engine.weight(q, x) for x in range(period)]
        profile = limiting_profile(period)
        mean = Fraction(sum(values), q*period)
        full.append(dict(q=q, period=period, mean=str(mean),
                         second_moment=str(Fraction(sum(x*x for x in values),
                                                    q*q*period)),
                         centered_l1_to_period_profile=str(sum(
                             abs(Fraction(x, q)-mean*h)
                             for x, h in zip(values, profile))/period)))
    engine.count.cache_clear()
    return dict(shifted_pairs=pairs, complete_periods=full,
                stationary_orbit_errors_squared=[
                    dict(q=q, modulus=315, value=float(shifted_stationary_error(q, 315)))
                    for q in (4, 16, 64, 256, 1024)])


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
