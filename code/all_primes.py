"""Checks of the unit-lift projections and the block records in the notebook.

The saved distributions use exact rational arithmetic. The separate routines
for finite Fourier calculations use complex floats, with test tolerances.
"""
from collections import Counter, defaultdict
from cmath import exp, pi
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import gcd, prod

from dyadic import v2
from full_reset import band_tuple
from reverse_coding import prefix
from windows import subsets


@lru_cache(None)
def units(m):
    return tuple(x for x in range(m) if gcd(x, m) == 1)


def phase(x, m):
    return exp(2j*pi*(x % m)/m)


def projection(f, m, d, r):
    """Orthogonal projection onto phase -r and lifts from U_(m/d)."""
    if m % d:
        raise ValueError("expected a divisor")
    groups = defaultdict(list)
    for x in units(m):
        groups[x % (m//d)].append(x)
    result = {}
    for xs in groups.values():
        avg = sum(f[x]*phase(r*x, m) for x in xs)/len(xs)
        for x in xs:
            result[x] = phase(-r*x, m)*avg
    return result


def multiplier(f, m, b):
    """One output block, taking f at conductor m/gcd(m,b)."""
    g = gcd(m, b)
    return {x: phase(-x, m)*f[(-b//g*x) % (m//g)] for x in units(m)}


def bin_law(boundaries, allowed):
    """Ordered recurrence, retaining at most one digit per bin.

    The key consists of the digit count, valuation and final residue.
    Use uniform input on residues modulo the supplied odd modulus in
    each call of the returned function.
    """
    @lru_cache(None)
    def law(m, j, i):
        lo, hi = boundaries[0], boundaries[i]
        if j == 0:
            return Counter({(0, 0, x): Q(lo, hi*m) for x in range(m)})
        ans = Counter()
        for p in range(i):
            y = boundaries[p]
            for b in range(y, boundaries[p+1]):
                if b in allowed:
                    for (_, v, x), mass in law(m, j-1, p).items():
                        ans[j, v+v2(b), (1-b*x) % m] += mass*Q(y, hi*b)
        return ans

    return lambda m, j: law(m, j, len(boundaries)-1)


def blocks(word, width, D):
    result = [[0, 0] for _ in range((D+width-1)//width)]
    for digit in word:
        i = (digit.bit_length()-1)//width
        result[i][0] += 1
        result[i][1] += v2(digit)
    return tuple(map(tuple, result))


def model_blocks(width, D):
    """Independent digit law on records, aggregating by block first."""
    laws = []
    for i in range(0, D, width):
        law = Counter({(0, 0): Q(1)})
        for b in range(1 << i, 1 << min(i+width, D)):
            new = Counter()
            for (j, v), p in law.items():
                new[j, v] += p*Q(b, b+1)
                new[j+1, v+v2(b)] += p*Q(1, b+1)
            law = new
        laws.append(law)
    return {key: prod(law[pair] for law, pair in zip(laws, key))
            for key in product(*laws)}


def grid_blocks(k, width, D):
    """Count all odd starts, omitting the terminal digit."""
    hist = Counter()
    for b in range(1, 1 << k, 2):
        word, states = prefix(1 << k, b, 1 << D)
        if not states[-1]:
            word = word[:-1]
        hist[blocks(word, width, D)] += 1
    return {key: Q(n, 1 << (k-1)) for key, n in hist.items()}


def small_coupling(width, D):
    """Check the maximum difference on equal records over all words."""
    ranges = {}
    largest = pairs = 0
    for w in subsets(1, 1 << D):
        record = blocks(w, width, D)
        visits = band_tuple(w, 0, list(range(1, D+1)))
        group = ranges.setdefault(record, [])
        for prev in group:
            pairs += 1
            worst = max(abs(n-j)+abs(n-v-j+u)
                        for (n, v), (j, u) in zip(visits, prev))
            assert worst <= 2*max(sum(pair) for pair in record)
            largest = max(worst, largest)
        group.append(visits)
    return dict(width=width, D=D, records=len(ranges),
                pairs=pairs, largest_count_plus_drift_gap=largest)


def report():
    D = 4
    rows = []
    for width in (1, 2, 4):
        model = model_blocks(width, D)
        assert sum(model.values()) == 1
        for k in (6, 9, 12, 15):
            grid = grid_blocks(k, width, D)
            assert sum(grid.values()) == 1
            common = sum(min(v, model[key]) for key, v in grid.items())
            rows.append(dict(k=k, D=D, width=width, grid_records=len(grid),
                             model_records=len(model), common_mass=str(common),
                             total_variation=str(1-common)))
    return dict(odd_starts=rows, equal_records=[small_coupling(w, 3) for w in (1, 2, 3)])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
