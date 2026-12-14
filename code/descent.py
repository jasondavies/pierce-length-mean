"""Exact visit probabilities and paths within each level in research/drafts/sections/descent.tex.

Use natural width log(2)/d. The d-th power comparison avoids floating point.
Run python3 -B code/descent.py > data/descent.json in the repository root.
"""
from array import array
from collections import Counter
import json
from math import gcd

from tuned_samples import tuned


def ancestors(n):
    """Number of starting values visiting each x, with the last zero included."""
    w = array('Q', [1])*(n+1)
    w[0] = 0
    for x in range(n, 0, -1):
        w[n % x] += w[x]
    assert w[0] == n
    return w


def levels(n, w, d):
    """floor(log_2((z / visit_probability)^d)) by integer arithmetic."""
    if d < 1:
        raise ValueError('d must be positive')
    level = array('i', [-1])
    for x in range(1, n+1):
        z = x//gcd(x, n)
        level.append(((z*n)**d//w[x]**d).bit_length()-1)
    return level


def qualifies(n, w, x, r, d):
    s = x
    for _ in range(r):
        s = n % s
        if not s:
            return False
    return (gcd(x, n) == gcd(s, n) and x**d < 2*s**d
            and w[s]**d < 2*w[x]**d)


def decompose(n, w, level):
    """Find all paths at a fixed level, checking maximality and uniqueness."""
    has_parent = bytearray(n+1)
    for x in range(1, n+1):
        y = n % x
        assert level[y] <= level[x]
        if level[y] == level[x]:
            assert not has_parent[y] and 2*w[x] > w[y]
            has_parent[y] = 1
    for x in range(1, n+1):
        if has_parent[x]:
            continue
        end = x
        k = 1
        mass = w[x]
        while level[n % end] == level[x]:
            end = n % end
            k += 1
            mass += w[end]
        yield x, end, k, mass


def exact(n, d=1, r=2):
    w = ancestors(n)
    level = levels(n, w, d)
    path_lengths = Counter()
    path_masses = Counter()
    total_heads = total_approx = 0
    for x, s, k, mass in decompose(n, w, level):
        assert gcd(n, x) == gcd(n, s)
        assert (x*w[s])**d < 2*(s*w[x])**d
        path_lengths[str(k)] += 1
        path_masses[str(k)] += mass
        total_heads += w[x]
        total_approx += k*w[x]
    assert sum(int(k)*v for k, v in path_lengths.items()) == n
    levels_sum = sum(w[x] for x in range(1, n+1) if level[x] != level[n % x])
    retained = sum(w[x] for x in range(1, n+1) if qualifies(n, w, x, r, d))
    total = sum(w)-n
    assert sum(path_masses.values()) == total
    assert total_approx <= total and total**d <= 2*total_approx**d
    assert total_heads <= levels_sum <= total
    assert 0 <= total-retained <= r*levels_sum
    return dict(n=n, d=d, successors=r, sum_length=total, sum_levels=levels_sum,
                head_visits=total_heads, sum_head_times_size=total_approx,
                retained_visits=retained, paths=dict(path_lengths),
                visits_by_path_size=dict(path_masses))


def report():
    return [exact(n, d, r) for n, d, r in
            [(tuned(y), 1, 1) for y in range(3, 8)]
            + [(tuned(6), 2, 2), (65536, 1, 2), (65537, 1, 2), (232791, 1, 3),
               (720719, 1, 2), (720720, 1, 2), (720721, 1, 2)]]


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
