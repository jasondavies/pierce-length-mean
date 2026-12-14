"""Exact CRT, affine collision and averaging checks for research/drafts/sections/reciprocals.tex."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import gcd, prod

from multiples import formal
from reverse_coding import affine
from windows import subsets


def crt(n, v, w, j):
    p, c = affine(v)
    r, d = affine(w)
    g = gcd(p, r)
    q = r//g
    t, rem = divmod(n*(d-c)-j, g)
    if rem:
        return None
    return (n*c+p*t*pow(p//g, -1, q)) % (p*q), p*q


def phase(n, v, w, j, h, y):
    """Return the CRT phase modulo one, split at the short suffix."""
    p, c = affine(v)
    r, d = affine(w)
    g = gcd(p, r)
    q = r//g
    if (n*(d-c)-j) % g:
        return None
    length = 0
    for length in range(1, len(v)+1):
        p2 = prod(v[-length:])
        if (p2//gcd(p2, g))**5 >= q:
            break
    u, z = v[:-length], v[-length:]
    p1, c1 = affine(u)
    p2, c2 = affine(z)
    g2 = gcd(p2, g)
    g1 = g//g2
    a, b = p1//g1, p2//g2
    assert p == g*a*b and gcd(b, g1) == gcd(a*b, q) == 1
    eps = (-1)**len(z)
    residue = c1 % g1
    d2, rem = divmod(n*(d-eps*p2*residue-c2)-j, g)
    assert rem == 0
    freq = d2*pow(b, -1, q) % q
    ia = pow(a, -1, q)
    real = F(h*(n*c2-y), g*b*q)
    dependent = F(h*freq*ia, q) + real/a
    fixed = F(-h*n*eps*(c1-residue)*ia, g1*q) + F(h*n*eps*c1, g1*q*a)
    return (fixed + dependent) % 1


def determinant(triple):
    (x, y), (r, s), (v, w) = triple
    return (r-x)*(w-y)-(v-x)*(s-y)


def line_check(points, scale):
    """Test the line and formal inverse for all words with a common residue."""
    a = next(iter(points))
    b = next((p for p in points if p[0] != a[0]), None)
    if b is None:
        return False
    r = b[0]-a[0]
    t = b[0]*a[1]-a[0]*b[1]
    for point, words in points.items():
        assert determinant((a, b, point)) == 0
        for w in words:
            assert formal(scale*r, scale*t, w) is not None
    return True


def fibers(n, d, g, cutoff, slope):
    """Group congruence solutions by the suffix left after choosing the short prefix."""
    groups = defaultdict(lambda: defaultdict(list))
    size = Counter()
    for v in subsets(1, cutoff):
        p, c = affine(v)
        if p % g or gcd(p//g, d) != 1:
            continue
        residue = (n*c+slope*(p//g)) % d
        size[residue] += 1
        # Here use 7 instead of 100 in the squared cutoff. 7 is still > 6.
        i = 0
        while i < len(v):
            m = prod(v[:i+1])
            if 7*g*gcd(n, d)*(m//gcd(m, g))**2 > d:
                break
            i += 1
        u, z = v[:i], v[i:]
        m, c1 = affine(u)
        g1 = gcd(m, g)
        groups[residue, g1, z][m//g1, c1].append(u)
    nontrivial = sum(line_check(points, g1) for (_, g1, _), points in groups.items())
    return dict(n=n, d=d, g=g, cutoff=cutoff, slope=slope, inputs=sum(size.values()),
                max_fiber=max(size.values(), default=0), groups=len(groups), lines=nontrivial)


def correlations(n, first, cutoff, shift, k):
    words = [v for v in subsets(1, cutoff) if v and prod(v[:-1]) <= first < prod(v)]
    classes = {}
    for w in words:
        p, c = affine(w)
        classes[w] = p, n*c % p
    counts = [sum(i % p == r for p, r in classes.values())
              for i in range(1, n+max(k, shift+1)+1)]
    actual = sum(counts[i]*counts[i+shift] for i in range(n))
    main = F(0)
    checked = 0
    composite = 0
    moduli = Counter()
    literal = 0
    for v, w in product(words, repeat=2):
        result = crt(n, v, w, shift)
        if result is None:
            continue
        residue, step = result
        main += F(1, step)
        literal += (n-residue)//step-(-residue)//step
        p, a = classes[v]
        r, b = classes[w]
        assert residue % p == a and (residue+shift) % r == b
        moduli[step] += 1
        composite += gcd(p, r) > 1
        checked += 1
        assert phase(n, v, w, shift, 7, F(-13, 9)) == F(7*(residue+F(13, 9)), step) % 1
    assert actual == literal
    mu = sum(F(1, p) for p, _ in classes.values())
    sq = sum((F(sum(counts[i:i+k]), k)-mu)**2 for i in range(n))/n
    return dict(n=n, first=first, cutoff=cutoff, shift=shift, k=k, words=len(words),
                compatible=checked, shared=composite, main=str(main), actual=str(F(actual, n)),
                distinct_moduli=len(moduli), smoothed_error=str(sq))


def report():
    examples = [(2, 1009, 1, 12, -2), (6, 10007, 2, 12, 3),
                (9, 3009, 4, 13, 0), (5, 65536, 3, 12, -5)]
    return dict(fibers=[fibers(*parameters) for parameters in examples],
                averages=[correlations(n, r, 10, j, 19)
                          for n, r, j in [(160, 13, 0), (840, 25, 2), (1021, 25, 6),
                                         (1152, 33, 5), (2310, 40, 0)]])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
