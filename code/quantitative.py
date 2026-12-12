"""Exact checks for the conditional kernel and several signed tests.

In the finite examples the moduli need not be in the asymptotic range.
Each contrast is the full density minus the density after forgetting a
specified initial interval. All arithmetic is integral or rational.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import gcd, lcm, prod

from group_count import guard, large_set, odd, prime_parts
from reverse_coding import affine
from typical_windows import rough_tree, suffix_labels
from windows import density, period_phase, subsets


def intersection(left, right):
    """Intersect two classes (residue, modulus). None means impossible."""
    if left is None or right is None:
        return None
    x, a = left
    y, b = right
    h = gcd(a, b)
    if (x-y) % h:
        return None
    change = ((y-x)//h)*pow(a//h, -1, b//h) % (b//h)
    return x+a*change, a*(b//h)


def pullback(word, remainder, modulus):
    """Pull one congruence back to the input of the true word."""
    p, phase = affine(word)
    slope = p*(-1)**len(word)
    h = gcd(p, modulus)
    if (remainder-phase) % h:
        return None
    den = modulus//h
    value = ((remainder-phase)//h)*pow(slope//h, -1, den) % den
    return value, den


def image(word, x):
    for a in word:
        x = 1-a*x
    return x


def kernel_input(prior, true, tests, small=None):
    """Expectation of a density product given a class of initial inputs."""
    mass = prior[1]
    condition = prior
    for w in tests:
        m, c = period_phase(w)
        if small is not None:
            m = prod(odd(prime_parts(a, small)[0]) for a in w)
        condition = intersection(condition, pullback(true, c, m))
        if condition is None:
            return Q()
        mass *= m
    return Q(mass, condition[1])


def conditional_classes(lo, hi, z, prior):
    """Check the two sources of discrepancy in the conditional kernel."""
    assert prior[1] % 2
    words = [u for u in subsets(lo, hi) if guard(u, z)]
    fixed = large_set((prior[1],), z)
    types = Counter()
    for actual, u, v in product(words, repeat=3):
        all_words = actual, u, v
        labels = suffix_labels(all_words, z)
        exceptional = (large_set(u+v, z) & fixed)-large_set(actual, z)
        mismatch = any(h > 1 for h in Counter(p for p, _ in labels).values())
        exact = kernel_input(prior, actual, (u, v))
        reduced = kernel_input(prior, actual, (u, v), z)*rough_tree(all_words, z)
        if not exceptional and not mismatch:
            assert exact == reduced
        if exact and reduced != exact:
            assert exact >= (z+1)*reduced
        mode = ('fixed' if exceptional else 'free') + ('_different' if mismatch else '_aligned')
        types[mode, exact != reduced] += 1
    return dict(lo=lo, hi=hi, z=z, prior=prior, triples=len(words)**3,
                counts={k+('_changed' if changed else '_same'): n
                        for (k, changed), n in sorted(types.items())})


@lru_cache(None)
def contrast(start, reset, hi):
    row = Counter()
    for w in subsets(start, hi):
        mass = Q(start, hi*prod(w))
        row[w] += mass
        row[tuple(a for a in w if a >= reset)] -= mass
    return tuple((v, q) for v, q in row.items() if q)


def moment_forward(prior, stages):
    """Propagate the signed-square-weighted mass on a common period."""
    x, modulus = prior
    m = lcm(modulus, *(period_phase(w)[0] for _, *cuts in stages
                       for w, _ in contrast(*cuts)))
    law = {z: Q(modulus, m) for z in range(x, m, modulus)}
    totals = []
    for start, sub, reset, hi in stages:
        for a in range(start, hi):
            new = defaultdict(Q)
            for y, mass in law.items():
                new[y] += mass*Q(a, a+1)
                new[(1-a*y) % m] += mass*Q(1, a+1)
            law = new
        weights = contrast(sub, reset, hi)
        for y in law:
            law[y] *= sum(q*density(v, y) for v, q in weights)**2
        totals.append(sum(law.values()))
    return m, totals


def moment_backward(prior, stages):
    """Expand all signed squares and solve the simultaneous input classes."""
    row = {((), prior): Q(1)}
    totals = []
    for start, sub, reset, hi in stages:
        new = defaultdict(Q)
        weights = contrast(sub, reset, hi)
        for (past, condition), mass in row.items():
            for w in subsets(start, hi):
                true = past+w
                mw = mass*Q(start, hi*prod(w))
                for (left, a), (right, b) in product(weights, repeat=2):
                    joint = condition
                    term = mw*a*b
                    for v in (left, right):
                        d, c = period_phase(v)
                        term *= d
                        joint = intersection(joint, pullback(true, c, d))
                    if joint is not None:
                        new[true, joint] += term
        row = {key: mass for key, mass in new.items() if mass}
        totals.append(sum(mass*Q(prior[1], d) for (_, (_, d)), mass in row.items()))
    return totals


def paired(prior, stages):
    modulus, totals = moment_forward(prior, stages)
    independent_check = moment_backward(prior, stages)
    assert totals == independent_check
    single = [moment_forward(prior, [s])[1][-1] for s in stages]
    return dict(prior=prior, stages=stages, period=modulus,
                successive_moments=list(map(str, totals)),
                product_with_reset=str(prod(single)))


def report():
    return dict(
        scope="Small exact identities with prescribed initial congruences.",
        classes=conditional_classes(5, 10, 3, (2, 15)),
        signed=[paired(prior, [(2, 3, 5, 6), (6, 7, 9, 11)])
                for prior in [(0, 1), (1, 3), (2, 5), (2, 15)]],
    )


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
