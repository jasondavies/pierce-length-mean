"""Exact stopped two-word comparisons for research/drafts/sections/spacing.tex."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod

from remaining import trajectory
from reverse_coding import affine
from windows import subsets


def split(word, bound):
    """Cut after the first strict crossing, retaining the unused suffix."""
    p = 1
    for i, a in enumerate(word, 1):
        p *= a
        if p > bound:
            return word[:i], word[i:]
    return word, ()


def stopped(n, x, b1, b2, cutoff):
    v, y = trajectory(n, x, b1, cutoff)
    w, z = trajectory(n, y, b2, cutoff)
    return v, w, z


def inverse_interval(v, lower, upper):
    p, c = affine(v)
    scale = Q((-1)**len(v), p)
    left, right = (lower-c)*scale, (upper-c)*scale
    return (left, right) if left < right else (right, left)


def intervals(b1, b2, cutoff):
    """All stopped words and exact intervals, independent of the dividend."""
    atoms = {}
    for full in subsets(1, cutoff):
        v, tail = split(full, b1)
        w, suffix = split(tail, b2)
        if suffix:
            continue
        bound = w[-1]+1 if prod(w) > b2 else cutoff
        left, right = inverse_interval(w, Q(0), Q(1, bound))
        assert right <= Q(1, v[-1]+1) if prod(v) > b1 else right <= Q(1, cutoff)
        pair = inverse_interval(v, left, right)
        assert pair == inverse_interval(v+w, Q(0), Q(1, bound))
        atoms[v, w] = pair
    ends = sorted(atoms.values())
    assert ends[0][0] == 0 and ends[-1][1] == 1
    assert all(b == c for (_, b), (c, _) in zip(ends, ends[1:]))
    return atoms


def key(n, v, w, b1):
    g = gcd(n, prod(v))
    assert g*gcd(n//g, prod(w)) == gcd(n, prod(v+w))
    return (v[-1] if prod(v) > b1 else 0, len(v), g, w)


def tv(left, right):
    return sum(abs(left[k]-right[k]) for k in set(left)|set(right))/2


def compare(n, b1, b2, cutoff, units=False):
    atoms = intervals(b1, b2, cutoff)
    grid = Counter()
    for x in range(1, n+1):
        if units and gcd(n, x) != 1:
            continue
        v, w, z = stopped(n, x, b1, b2, cutoff)
        left, right = atoms[v, w]
        assert n*left <= x <= n*right
        assert gcd(n, x*prod(v+w)) == gcd(n, z)
        grid[v, w] += 1
    total = sum(grid.values())
    laws = Counter(), Counter()
    full, real = Counter(), Counter()
    for (v, w), (a, b) in atoms.items():
        prob = Q(grid[v, w], total)
        full[v, w] = prob
        real[v, w] = b-a
        k = key(n, v, w, b1)
        laws[0][k] += prob
        laws[1][k] += b-a
    assert tv(*laws) <= tv(full, real)
    return dict(n=n, b1=b1, b2=b2, cutoff=cutoff, units=units,
                complete_words=len(atoms), statistics=len(laws[1]),
                full_tv=str(tv(full, real)), grouped_tv=str(tv(*laws)),
                past_n=str(sum(p for (v, w), p in full.items() if prod(v+w) > n)))


def frequency_counts(products, first):
    reps = Counter(Q(h, p) for h in range(first, 2*first) for p in products)
    return len(reps), sum(k*k for k in reps.values())


def report():
    return [compare(n, b1, b2, cutoff, units)
            for n, b1, b2, cutoff in ((1001, 3, 17, 12), (4096, 7, 70, 14),
                                      (10007, 7, 120, 15), (27720, 8, 300, 16))
            for units in (False, True)]


if __name__ == '__main__':
    print(json.dumps(report(), sort_keys=True, indent=2))
