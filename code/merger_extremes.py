"""Merger counts and the auxiliary Poisson maximum of merger-extremes.tex.

Trajectory and finite-ring counts are exact. The floating-point example for
the proxy uses a mean of 2*s and a deterministic penalty. It does not
approximate the algorithm at the small exponents in the first example.
"""
from collections import Counter
from fractions import Fraction
import json
from math import exp, floor, lgamma, log, log1p, pi, sqrt

from dyadic import v2


def cutoff_counts(k, d, odd=False):
    """Count endpoint multiplicities, using zero for early termination."""
    if not 1 <= d <= k:
        raise ValueError("expected 1 <= d <= k")
    n, upper = 1 << k, 1 << (k-d)
    counts = [0]+[int(not odd or m % 2) for m in range(1, n+1)]
    for m in range(n, upper, -1):
        counts[n % m] += counts[m]
    return Counter({m: c for m, c in enumerate(counts[:upper+1]) if c})


def density(d, m, count, odd=False):
    """D(m) given the number of starts ending at m."""
    return Fraction(count, 1 << (1+d+v2(m)-int(odd)))


def ideal_hits(p, size):
    """Distribution of a hit set with independent uniform multipliers mod p.

    The integer state suffices through the information of whether it is zero.
    Start with p possible inputs and use p choices at each step.
    """
    if p < 3 or size < 0:
        raise ValueError("expected an odd prime and a nonnegative count")
    paths = {(True, 0): 1, (False, 0): p-1}
    for i in range(size):
        new = Counter()
        for (zero, hits), count in paths.items():
            new[False, hits | (1 << i)] += count*(p if zero else 1)
            if not zero:
                new[True, hits] += count
                new[False, hits] += count*(p-2)
        paths = new
    result = Counter()
    for (_, hits), count in paths.items():
        result[hits] += Fraction(count, p**(size+1))
    return result


def normalizer(s):
    """Solve the centering equation by bisection in log scale."""
    scale = log(2)*sqrt(2*s)
    beta = 1+log(2)
    offset = log(scale/(beta*sqrt(2*pi)))
    lo, hi = 0., 1.
    while offset > hi**2/2+2*log(hi):
        hi *= 2
    for _ in range(70):
        mid = (lo+hi)/2
        if offset > mid**2/2+2*log(mid):
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def poisson_tail(mean, threshold):
    """Floating P(Pois(mean) >= threshold) above the mean, by ratios."""
    if not 0 < mean < threshold:
        raise ValueError("threshold must exceed a positive mean")
    term = exp(threshold*log(mean)-mean-lgamma(threshold+1))
    total = term
    while term > 1.e-18*total:
        threshold += 1
        term *= mean/threshold
        total += term
    return total


def proxy_cdf(s, x):
    """Independent Poisson proxy with 0 <= i <= floor(s^(2/3))."""
    lam = log(2)
    u = normalizer(s)
    mean = 2*s
    start = mean+sqrt(mean)*(u+x/u)
    end = round(s**(2/3))
    while end**3 > s*s:
        end -= 1
    while (end+1)**3 <= s*s:
        end += 1
    log_cdf = 0.
    for i in range(end+1):
        threshold = floor(start+(1+lam)*i/lam)+1
        log_cdf += log1p(-poisson_tail(mean, threshold))
    return exp(log_cdf)


def examples():
    grids = []
    for k, d in ((10, 3), (14, 5), (18, 6)):
        for odd in (False, True):
            counts = cutoff_counts(k, d, odd)
            population = 1 << (k-int(odd))
            dead = counts.pop(0, 0)
            assert dead+sum(counts.values()) == population
            weighted = sorted((density(d, m, c, odd), c)
                              for m, c in counts.items())
            cumulative = 0
            for value, c in weighted:
                cumulative += c
                if 2*cumulative >= population-dead:
                    break
            grids.append(dict(k=k, d=d, odd=odd, starts=population,
                              early_terminations=dead, positive_states=len(counts),
                              largest_count=max(counts.values()),
                              median_D_on_positive_paths=str(value)))
    x_values = [0, 1, 2]
    proxy = [dict(s=s, u=round(normalizer(s), 8),
                  cdf=[round(proxy_cdf(s, x), 7) for x in x_values])
             for s in (100, 1000, 10000, 100000)]
    return dict(exact_grids=grids, independent_poisson_proxy=proxy, x=x_values,
                gumbel_cdf=[round(exp(-exp(-x)), 7) for x in x_values])


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
