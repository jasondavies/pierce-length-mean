"""Finite algebra for the comparison on the tuned denominators.

The certificate for C_* uses only integers, rational numbers and elementary
bounds on exponential series. There is no floating point step in the bounds.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb, factorial, gcd, isqrt, prod

from reverse_coding import primes_below
from windows import subsets


def ordered_count(t, k):
    if k == 0:
        return int(t == 1)
    result = 1
    for p in primes_below(isqrt(t) + 1):
        i = 0
        while t % p == 0:
            i += 1
            t //= p
        result *= comb(k + i - 1, i)
    return result * (k if t > 1 else 1)


def common_suffix(n, edges, reserve):
    """Total squared equal-digit weights at each count and product removed.

    For each bin [Y,Z) the loop includes the factor Y^2/(a R^2). Every
    possible earlier suffix stops at its bin's left boundary Y.
    """
    @lru_cache(None)
    def weights(end):
        out = Counter({(0, 1): Q(1)})
        for i in range(end):
            y = edges[i]
            for a in range(y, edges[i + 1]):
                for (k, t), old in weights(i).items():
                    h = gcd(n // t, a)
                    if n // (t * h) % reserve == 0:
                        out[k + 1, t * h] += old * Q(y**2, a * edges[end]**2)
        return out

    if n % reserve:
        raise ValueError("reserve must divide n")
    return weights(len(edges) - 1)


def stopped_real(n, edges, need, cell_cap, digit_cap):
    """Distribution over count, gcd and block boundaries by composing one block at a time."""
    @lru_cache(None)
    def paths(index, den):
        if index == len(edges) - 1:
            return Counter({(0, 1, ()): Q(1)})
        out = Counter()
        for end in range(index+1, min(len(edges), index + cell_cap + 1)):
            start, last, stop = edges[index], edges[end - 1], edges[end]
            for word in subsets(start, stop):
                count = len(word)
                if count > digit_cap or sum(a < last for a in word) >= need:
                    continue
                if count < need and end != len(edges) - 1:
                    continue
                h = gcd(den, prod(word))
                for (j, r, ends), weight in paths(end, den // h).items():
                    out[count + j, h * r, (stop,) + ends] += weight * Q(start, stop * prod(word))
        return out
    return paths(0, n)


def c_simple():
    # Lower bound exp(x) by its partial sum, then use decreasing expectation.
    total = Q()
    for j in range(2, 17):
        x = Q(j, 2)
        k = (j + 1) // 2
        poly = sum((k-i) * x**i / factorial(i) for i in range(k))
        total += (Q(2, j) - Q(2, j+1)) * poly / sum(x**i / factorial(i) for i in range(25))
    assert total < Q(29, 50)
    assert (Q(41, 100) - Q(1, 17)) ** 2 > Q(2, 17)
    return total


def c_bounds(limit=256, mesh=128, bits=112):
    """Use convexity on each interval with a fixed rounded exponent.

    The lower sum uses midpoints and the upper sum uses endpoint averages.
    The integral after limit+1/2 is estimated using the Poisson probability
    at the nearest integer as detailed in research/drafts/sections/factorization.tex.
    """
    if mesh % 2 or limit < 32 or mesh <= 0 or bits <= 0:
        raise ValueError("positive bits and even mesh required, limit >= 32")
    scale = 1 << bits

    def interval(i, m, k):
        # Enclose F(x) = E[(k-Z_x)_+], x=i/m, scaled by 2**bits.
        term_lo = term_hi = scale
        sum_lo = sum_hi = scale
        poly_lo = poly_hi = k * scale
        for j in range(1, 2 * k + bits + 2):
            d = j * m
            term_lo = term_lo * i // d
            term_hi = (term_hi * i + d - 1) // d
            sum_lo += term_lo
            sum_hi += term_hi
            if j < k:
                poly_lo += (k - j) * term_lo
                poly_hi += (k - j) * term_hi
        # Every later ratio is at most 1/2.
        sum_hi += term_hi
        return (scale * poly_lo // sum_hi,
                (scale * poly_hi + sum_lo - 1) // sum_lo)

    low = high = 0
    for k in range(1, limit+1):
        # Use a finer quadrature near x=1.
        m = max(2, 2 * (mesh // (2 * isqrt(k))))
        i0 = max(m, k*m - m//2)
        previous = interval(i0, m, k)[1]
        for i in range(i0, k*m + m//2):
            lower = interval(2*i + 1, 2*m, k)[0]
            upper = interval(i + 1, m, k)[1]
            low += lower * 4 * m // (2*i + 1)**2
            high += (previous*m + 2*i*i - 1) // (2*i*i)
            high += (upper*m + 2*(i+1)**2 - 1) // (2*(i+1)**2)
            previous = upper
    # For z=limit+1/2, C_tail = sqrt(2/(pi*z)) within (1/10) z^(-3/2).
    q = 2*limit + 1
    tail_lo = isqrt(4*scale**2 * 10**6 // (3141593*q))
    tail_hi = 1 + isqrt(4*scale**2 * 10**6 // (3141592*q))
    radius = 1 + isqrt(8*scale**2 // (100*q**3))
    return Q(low+tail_lo-radius, scale), Q(high+tail_hi+radius, scale)


def report():
    bounds = c_bounds()
    suffix = common_suffix(2**6 * 3**4 * 5 * 7, (1, 4, 8, 10, 13, 16), 6)
    stopped = stopped_real(72, (1, 3, 5, 7, 10), 2, 3, 4)
    return dict(constant=dict(simple=str(c_simple()), limit=256, mesh=128, bits=112,
                              lower_numerator=str(bounds[0].numerator),
                              lower_denominator=str(bounds[0].denominator),
                              upper_numerator=str(bounds[1].numerator),
                              upper_denominator=str(bounds[1].denominator),
                              lower_millionths=int(bounds[0]*10**6),
                              upper_millionths=int(bounds[1]*10**6) + 1),
                suffix=[dict(k=k, t=t, weight=str(w), maps=ordered_count(t, k))
                        for (k, t), w in sorted(suffix.items())],
                stopping=dict(states=len(stopped), mass=str(sum(stopped.values())),
                              different_end_lists=len({ends for j, r, ends in stopped})))


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
