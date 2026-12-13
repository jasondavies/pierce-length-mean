"""Exact small cases of the comparison in paper/uniform-mean.tex.

This script uses only the standard library. The grid calculation uses
physical remainders under the original division rule. The independent
calculation uses the probability of each increasing word. All probabilities
are Fractions, including those of the intermediate overlapping intervals.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import gcd, prod


def distance(left, right):
    """Sum of absolute differences, also for subprobability measures."""
    return sum((abs(left[key] - right[key]) for key in left.keys() | right.keys()), Q())


def project(grid):
    """Drop the last numerator."""
    result = Counter()
    for (counts, removed, _), p in grid.items():
        result[counts, removed] += p
    return result


def word_record(word, edges):
    return tuple(sum(a <= q < b for q in word) for a, b in zip(edges, edges[1:]))


def literal(n, m, edges):
    """Run a physical path and then divide out just the common digit factor."""
    counts, r = [], 1
    for stop in edges[1:]:
        j = 0
        while m and n // m < stop:
            q, m = divmod(n, m)
            r = gcd(n, r*q)
            j += 1
        counts.append(j)
        if not 0 < stop*m < n:
            return None
    return tuple(counts), r, m//r


def exact_grid(n, edges, cap):
    """Literal iteration on the open grid through every cell in edges."""
    start = edges[0]
    size = (n-1)//start
    result = Counter()
    for m in range(1, size+1):
        atom = literal(n, m, edges)
        if atom and atom[1] <= cap:
            assert atom[1] * atom[2] * edges[-1] < n
            result[atom] += 1
    return Counter({atom: Q(count, size) for atom, count in result.items()})


def words(edges):
    for j in range(edges[-1]-edges[0]+1):
        yield from combinations(range(edges[0], edges[-1]), j)


def inverse_grid(n, edges, cap):
    """Use a class for each word and count its open endpoints."""
    start, stop = edges[0], edges[-1]
    size = (n-1)//start
    result = Counter()
    for word in words(edges):
        p, constant = 1, 0
        for a in word:
            p *= a
            constant = 1-a*constant
        h = gcd(n, p)
        if h > cap:
            continue
        d, b = n//h, p//h
        first = (d*constant) % b or b
        counts = word_record(word, edges)
        for z in range(first, (d-1)//stop+1, b):
            result[counts, h, z] += 1
    if not size:
        assert not result
    return Counter({atom: Q(count, size) for atom, count in result.items()})


def independent(n, edges, cap):
    """All real words through edges, with the cumulative factor cut."""
    result = Counter()
    for word in words(edges):
        p = prod(word)
        h = gcd(p, n)
        if h <= cap:
            result[word_record(word, edges), h] += Q(edges[0], edges[-1]*p)
    return result


def advance(n, grid, edges, cap):
    """Apply the same deterministic transition to both sides of a comparison."""
    result = Counter()
    for (counts, r, m), p in grid.items():
        atom = literal(n//r, m, edges)
        if atom:
            new_counts, h, z = atom
            if r*h <= cap:
                result[counts+new_counts, r*h, z] += p
    return result


def comparison(n, edges, joins, cap=None):
    """Compare laws keeping the complete count record at every junction.

    Each join is an index in edges. Adjacent joins can span several cells.
    The left and right halves of each comparison use the same real prefix.
    """
    cap = n if cap is None else cap
    assert edges[0] == 1 and joins[0] == 0 and joins[-1] == len(edges)-1
    assert all(x < y for x, y in zip(edges, edges[1:]))
    assert all(x < y for x, y in zip(joins, joins[1:]))

    @lru_cache(None)
    def actual(den, lo, hi, limit):
        segment = edges[lo:hi+1]
        out = exact_grid(den, segment, limit)
        if segment[-1]-segment[0] <= 11:
            assert out == inverse_grid(den, segment, limit)
        return out

    @lru_cache(None)
    def model(hi):
        return independent(n, edges[:hi+1], cap)

    def restart(lo, hi):
        result = Counter()
        for (record, r), p in model(lo).items():
            for (suffix, h, z), q in actual(n//r, lo, hi, cap//r).items():
                result[record+suffix, r*h, z] += p*q
        return result

    full = approx = actual(n, 0, joins[1], cap)
    total = Q()
    errors = []
    for prev, mid, end in zip(joins, joins[1:], joins[2:]):
        before = distance(full, approx)
        full, unchanged = (advance(n, grid, edges[mid:end+1], cap)
                           for grid in (full, approx))
        assert distance(full, unchanged) <= before
        assert unchanged == restart(prev, end)
        approx = restart(mid, end)
        step = distance(unchanged, approx)
        errors.append(str(step))
        total += step
        assert distance(full, approx) <= total

    assert full == exact_grid(n, edges, cap)
    final = model(joins[-1])
    terminal = distance(project(approx), final)
    total += terminal
    error = distance(project(full), final)
    grid_mass = sum(full.values(), Q())
    model_mass = sum(final.values(), Q())
    assert abs(grid_mass-model_mass) <= error <= total
    return dict(n=n, cap=cap, cutoffs=list(edges), joins=list(joins),
                grid_mass=str(grid_mass), model_mass=str(model_mass),
                overlap_errors=errors, last_error=str(terminal), error_bound=str(total),
                actual_error=str(error), positive_records=len(project(full)))


def report():
    return [comparison(n, edges, joins, cap) for n, cap in
            ((512, 8), (2310, 42), (4096, 4096), (5003, 5003), (7560, 54))
            for edges, joins in (((1, 2, 3, 4, 6, 8, 10, 12), (0, 2, 4, 5, 7)),
                                 ((1, 2, 4, 8, 11), (0, 1, 2, 3, 4)))]


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
