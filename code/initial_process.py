"""Counts and valuation gains in initial odd-numerator bands.

Log-decrease thresholds are specified as rational ratios. No logarithms
are needed to classify the actual visits. The records include exact
counts for small grids and raw totals from seeded samples on larger grids.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from random import Random

from dyadic import trajectory, v2

RATIOS = ((1, 1), (65, 64), (17, 16), (5, 4), (2, 1), (4, 1))


def band_visits(k, b, distance):
    if not 1 <= distance < k:
        raise ValueError("distance must be in [1,k)")
    shift = v2(b)
    visits = []
    for m, q, r, mu, v in trajectory(k, b):
        if not r:
            break
        d = q.bit_length()+shift
        assert d == k+1-mu.bit_length()
        if d > distance:
            break
        assert r >> (shift+v) < mu and v2(r) == shift+v
        visits.append((m, q, r, mu, v))
        shift += v
    if visits:
        assert visits[0][3] <= visits[-1][3] << distance
        assert sum(row[4] for row in visits[:-1]) <= distance
        assert sum(row[4] for row in visits) <= 2*distance
    return visits


def ratio_counts(visits):
    # Split the odd steps further and pool valuations of at least four.
    out = [[0 for _ in RATIOS] for _ in range(5)]
    for m, _, r, _, v in visits:
        row = out[min(4, v)]
        for i, (a, b) in enumerate(RATIOS):
            if b*m >= a*r:
                row[i] += 1
    return out


def aggregated(k, distance, samples=None, seed=20261212):
    n = 1 << k
    if samples is None:
        starts = range(1, n+1)
        count = n
    else:
        random = Random(seed)
        starts = (random.randrange(1, n+1) for _ in range(samples))
        count = samples
    gain = total = capped = 0
    table = [[0 for _ in RATIOS] for _ in range(5)]
    for start in starts:
        visits = band_visits(k, start, distance)
        total += len(visits)
        capped += min(len(visits), distance)
        gain += sum(row[4] for row in visits)
        current = ratio_counts(visits)
        for row, other in zip(table, current):
            for i, x in enumerate(other):
                row[i] += x
    assert total == sum(row[0] for row in table)
    return dict(k=k, distance=distance, numerators=count,
                selection='complete' if samples is None else 'sample',
                seed=None if samples is None else seed,
                count=total, capped_at_distance=capped, gain=gain,
                valuation_by_ratio=table)


def real_gap_test(q, a, b):
    """Compare the product formula against independent interval subsets."""
    if a < b or b < 1:
        raise ValueError('expected a/b >= 1')
    hi = max(q+1, (a*q+b-1)//b)
    mass = Q()
    for j in range(hi-q+1):
        for word in combinations(range(q, hi), j):
            p = Q(1)
            for digit in range(q, hi):
                p *= Q(1 if digit in word else digit, digit+1)
            if word == (q,):
                mass += p
    assert mass == Q(1, hi)
    return mass


def report():
    return {
        'scope': 'Exact integer thresholds. Large rows are exploratory samples, not asymptotic guarantees.',
        'row_groups': ['v=0', 'v=1', 'v=2', 'v=3', 'v>=4'],
        'columns_m_over_r_at_least': [f'{a}/{b}' for a, b in RATIOS],
        'exact': [aggregated(k, d) for k, d in [(10, 7), (13, 10), (16, 15)]],
        'sampled': [aggregated(k, d, samples, 20261212+k+d)
                    for k, d, samples in [(128, 64, 4000), (512, 256, 2000),
                                          (1024, 768, 2000), (4096, 3072, 500)]],
    }


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
