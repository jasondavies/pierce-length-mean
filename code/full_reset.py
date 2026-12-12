"""Finite checks for the small-prime estimate and the marked grid comparison.

All probabilities and second moments in the report use rational arithmetic.
The short digit ranges exercise the exact identities. The asymptotic error
estimates in the notebook do not use the sizes of these examples.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import prod

from dyadic import v2
from group_count import large_set, odd, prime_parts
from quantitative import intersection
from reverse_coding import prefix, primes_below
from windows import period_phase, subsets, valuation


def harmonic_step(law, choices):
    """Average over integer multipliers with weights proportional to 1/b."""
    m = len(law)
    updated = [Q() for _ in law]
    scale = sum(Q(1, b) for b in choices)
    for b in choices:
        weight = Q(1, b)/scale
        for x, probability in enumerate(law):
            updated[(1-b*x) % m] += probability*weight
    return updated


def stationary(m):
    """The stationary product on a finite odd modulus, using uniform lifts."""
    if m <= 0 or not m & 1:
        raise ValueError("expected a positive odd modulus")
    masses = [Q(1, m) for _ in range(m)]
    for p in primes_below(m+1):
        if m % p:
            continue
        for y in range(m):
            density = Q(1)
            power = p
            while m % power == 0 and (y-1) % power == 0:
                density += Q(p-1, p) if m % (power*p) == 0 else 1
                power *= p
            masses[y] *= Q(p, p+1)*density
    assert sum(masses) == 1
    return masses


def spectral_trace(m, choices):
    target = stationary(m)
    law = [Q(x == 0) for x in range(m)]
    trace = []
    for interval in choices:
        law = harmonic_step(law, list(range(*interval)))
        trace.append(str(m*sum((a-b)**2 for a, b in zip(law, target))))
    return dict(modulus=m, ranges=choices, density_square_error=trace)


@lru_cache(None)
def image_class(word, cutoff, z):
    """Class after making the old coordinates above z uniform at cutoff."""
    m, phase = period_phase(word)
    # Retain the full small part of m and just the recent large part.
    m //= prod(
        p for a in word if a < cutoff for p in prime_parts(a, z)[1])
    return phase % m, m


def inner(classes):
    condition = (0, 1)
    for c in classes:
        condition = intersection(condition, c)
        if condition is None:
            return 0
    return prod(m for _, m in classes)//condition[1]


def projection_examples(lo, cutoff, hi, z):
    words = list(subsets(lo, hi))
    tests = list(subsets(cutoff, hi))
    full = {w: image_class(w, lo, z) for w in words}
    projected = {w: image_class(w, cutoff, z) for w in words}
    old = {w: large_set(tuple(a for a in w if a < cutoff), z) for w in words}
    all_primes = {w: large_set(w, z) for w in words}
    pairs = Counter()
    triples = Counter()
    for w, v in product(words, repeat=2):
        overlap = bool(old[w] & all_primes[v] or old[v] & all_primes[w])
        left = inner([full[w], full[v]])
        right = inner([projected[w], projected[v]])
        assert overlap or left == right
        pairs[overlap, left != right] += 1
    for w in words:
        for a, b in product(tests, repeat=2):
            overlap = bool(old[w] & (all_primes[a] | all_primes[b]))
            left = inner([full[w], full[a], full[b]])
            right = inner([projected[w], full[a], full[b]])
            assert overlap or left == right
            triples[overlap, left != right] += 1

    def table(counts):
        return {("overlap" if overlap else "disjoint") +
                ("_changed" if changed else "_same"): amount
                for (overlap, changed), amount in sorted(counts.items())}
    return dict(digit_range=[lo, hi], cutoff=cutoff, z=z,
                pairs=table(pairs), mixed_squares=table(triples))


def posterior_at_cutoffs(k, old_end, cutoffs, z):
    """Probability of each p-occurrence given the reduced state at a cutoff."""
    n = 1 << k
    groups = {r: defaultdict(Counter) for r in cutoffs}
    count = 0
    # Use one fixed subpopulation at all cutoffs, even on these tiny grids.
    for b in range(1, n, 2):
        word, states = prefix(n, b, max(cutoffs))
        if not states[-1]:
            continue
        old = tuple(a for a in word if a < old_end)
        labels = large_set(old, z)
        count += 1
        for cutoff in cutoffs:
            part = tuple(a for a in word if a < cutoff)
            m = states[len(part)]
            exponent = valuation(part)
            assert m >> exponent & 1
            row = groups[cutoff][exponent, m >> exponent]
            row[0] += 1
            row.update(labels)
    estimates = []
    for cutoff in cutoffs:
        value = sum(Q(h*h, row[0]*count) for row in groups[cutoff].values()
                    for p, h in row.items() if p)
        estimates.append(str(value))
    assert all(Q(a) >= Q(b) for a, b in zip(estimates, estimates[1:]))
    return dict(k=k, old_end=old_end, cutoffs=cutoffs, z=z, positive=count,
                sum_squares=estimates)


def band_tuple(word, v, distances):
    shift = v
    summary = [[0, 0] for _ in distances]
    for a in word:
        for i, d in enumerate(distances):
            if a.bit_length()+shift <= d:
                summary[i][0] += 1
                summary[i][1] += v2(a)
        shift += v2(a)
    return tuple(tuple(pair) for pair in summary)


def exact_clock(distances, odd_only):
    """Dynamic program in digit order for the independent model."""
    d = max(distances)
    starts = {0: Q(1)} if odd_only else {
        v: Q(1, 1 << (v+1)) for v in range(d)}
    if not odd_only:
        starts[d] = Q(1, 1 << d)
    zero = tuple((0, 0) for _ in distances)
    live = {(v, zero): weight for v, weight in starts.items()}
    final = Counter()
    for q in range(1, 1 << d):
        new = Counter()
        amount = v2(q)
        for (shift, record), mass in live.items():
            index = q.bit_length()+shift
            if index > d:
                final[record] += mass
                continue
            new[shift, record] += mass*Q(q, q+1)
            marked = tuple((n+1, v+amount) if index <= target else (n, v)
                           for (n, v), target in zip(record, distances))
            new[shift+amount, marked] += mass*Q(1, q+1)
        live = new
    for (_, record), mass in live.items():
        final[record] += mass
    assert sum(final.values()) == 1
    return final


def grid_records(k, distances, odd_only):
    if not 0 < min(distances) <= max(distances) < k:
        raise ValueError("need distances in [1,k)")
    n = 1 << k
    hist = Counter()
    # Stop directly at the odd-part thresholds without an assumed digit law.
    for b in range(1, n+1, 2 if odd_only else 1):
        m = b
        visits = [[0, 0] for _ in distances]
        while m:
            part = odd(m)
            if part < 1 << (k-max(distances)):
                break
            q, m = divmod(n, m)
            assert m
            for i, d in enumerate(distances):
                if part >= 1 << (k-d):
                    visits[i][0] += 1
                    visits[i][1] += v2(q)
        hist[tuple(tuple(pair) for pair in visits)] += 1
    return hist


def law_comparison(k, distances, odd_only):
    actual = grid_records(k, distances, odd_only)
    model = exact_clock(distances, odd_only)
    count = sum(actual.values())
    differences = {x: Q(actual[x], count)-model[x]
                   for x in actual.keys() | model.keys()}
    tv = sum(abs(y) for y in differences.values())/2
    gain_difference = sum(y*x[-1][1] for x, y in differences.items())
    return dict(k=k, distances=distances, odd_only=odd_only, starts=count,
                actual_cells=len(actual), model_cells=len(model),
                total_variation=str(tv), gain_error=str(gain_difference))


def report():
    return dict(
        scope="Exact finite examples on small moduli and grids. No asymptotic estimates are fitted.",
        spectral=spectral_trace(45, [(7, 17), (19, 40), (41, 69), (70, 107)]),
        projection=projection_examples(4, 7, 11, 3),
        posterior=posterior_at_cutoffs(15, 10, [10, 16, 32, 64, 128], 3),
        joint=[law_comparison(k, [2, 4, 5], odd_only)
               for k in (9, 13, 16) for odd_only in (False, True)],
    )


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
