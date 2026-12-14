"""Exact stopped partitions and residual denominators in research/drafts/sections/remaining.tex."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod

from reverse_coding import affine
from windows import subsets


def real_stop(bound, stop):
    """Probabilities indexed by the first crossing word, or a word that never crosses."""
    weights = {}
    for w in subsets(1, stop):
        p = prod(w)
        if p > bound:
            if prod(w[:-1]) > bound:
                continue
            limit = w[-1]+1
        else:
            limit = stop
        weights[w] = Q(1, p * limit)
    assert sum(weights.values()) == 1
    return weights


def trajectory(n, x, bound, stop):
    m = x
    w = ()
    p = 1
    while m and n//m < stop and p <= bound:
        a, m = divmod(n, m)
        p *= a
        w += (a,)
    return w, m


def calculate(n, bound, stop, units=False):
    law = real_stop(bound, stop)
    words, gains = Counter(), Counter()
    total = 0
    for x in range(1, n+1):
        if units and gcd(n, x) > 1:
            continue
        w, m = trajectory(n, x, bound, stop)
        p, phase = affine(w)
        assert m == n*phase + (-1)**len(w)*p*x
        assert gcd(n, m) == gcd(n, x*p)
        assert w in law
        words[w] += 1
        gains[gcd(n, m)] += 1
        total += 1
    assert sum(gains.values()) == total
    worst = max(abs(words[w] - total*q) for w, q in law.items())
    if not units:
        assert worst <= 2
    return dict(n=n, bound=bound, stop=stop, coprime=units,
                mass=total, atoms=len(law), max_count_error=str(worst),
                p_one_grid=str(Q(gains[1], total)),
                p_one_real=str(sum(q for w, q in law.items() if gcd(n, prod(w)) == 1)),
                reciprocal_grid=str(sum(Q(c, g*total) for g, c in gains.items())),
                reciprocal_real=str(sum(q/gcd(n, prod(w)) for w, q in law.items())),
                crossing_grid=str(Q(sum(v for w, v in words.items() if prod(w) > bound), total)))


def report():
    return [calculate(n, b, x, units)
            for n, b, x in ((720, 6, 9), (17280, 30, 11), (77760, 48, 14), (65537, 80, 13))
            for units in (False, True)]


if __name__ == '__main__':
    print(json.dumps(report(), sort_keys=True, indent=2))
