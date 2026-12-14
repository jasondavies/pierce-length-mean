"""Exact checks for the two-parameter spacing argument of research/drafts/sections/multiples.tex."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd

from reverse_coding import affine
from spacing import compare
from windows import subsets


def formal(a, z, word):
    """Return the formal integer input and free divisor count, or None if impossible."""
    free = 0
    for digit in reversed(word):
        free += (z == a)
        z, r = divmod(a-z, digit)
        if r:
            return None
    return z, free


def pairs(e, k, r, first, cutoff):
    b = e*k
    points = []
    for v in subsets(1, cutoff):
        p, c = affine(v)
        if r <= p < 2*r:
            points.extend((v, p, c, h) for h in range(first, 2*first))
    zero = 0
    collisions = Counter()
    anomalous = 0
    for (v, p, c, h), (w, q, f, j) in product(points, repeat=2):
        d = h*q-j*p
        if b*abs(d) > p*q:
            continue
        raw = e*(h*c*q-j*f*p)
        z = raw % (p*q)
        if 2*z > p*q:
            z -= p*q
        if k*abs(z) > p*q:
            continue
        if not d:
            zero += 1
            continue
        assert z % gcd(p, q) == 0
        left, right = formal(e*d, z, v), formal(e*d, z, w)
        assert left is not None and right is not None
        assert left[1] <= 1 and right[1] <= 1
        anomalous += bool(left[1] or right[1])
        collisions[d, z, v, w] += 1
    for (d, z, v, w), count in collisions.items():
        g = gcd(affine(v)[0], affine(w)[0])
        assert count <= 1+first*Q(g, r)
    return dict(e=e, k=str(k), r=r, first=first, cutoff=cutoff,
                frequencies=len(points), equal_first=zero, free_step=anomalous,
                near_first=sum(collisions.values()), records=len(collisions))


def average(e, k, b1, b2, cutoff, units):
    values = [compare(e*j, b1, b2, cutoff, units) for j in range(k, 2*k)]
    output = dict(e=e, k=k, b1=b1, b2=b2, cutoff=cutoff, units=units)
    for key in ('full_tv', 'grouped_tv', 'past_n'):
        output[key] = str(sum(Q(row[key]) for row in values)/k)
    return output


def report():
    return dict(pairs=[pairs(e, k, r, h, 12)
                       for e, k, r, h in ((2, 11, 7, 7), (6, 5, 13, 4),
                                           (10, Q(7, 3), 18, 5), (3, 20, 17, 7))],
                averages=[average(e, k, 5, 16, 10, units)
                          for e, k in ((6, 13), (30, 7), (120, 5)) for units in (False, True)])


if __name__ == '__main__':
    print(json.dumps(report(), sort_keys=True, indent=2))
