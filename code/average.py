"""Integer and rational checks for research/drafts/sections/average.tex.

Run python3 -B code/average.py > data/average.json from the repository root.
"""
from fractions import Fraction
import json
from math import gcd


def unroll(n, x, limit=4):
    digits, states = [], [x]
    while x and len(digits) < limit:
        q, x = divmod(n, x)
        states.append(x)
        digits.append(q)
    return digits, states


def reconstruct(q, k, l, y, w):
    """Map (x3,h3) to (denominator,x0,h1,h2), with signed coordinates."""
    z = y+w
    v, rem = divmod(l*z-w, q+k)
    if rem:
        return None
    h, rem = divmod(k*z+(k-1)*v, q)
    if rem:
        return None
    x = z+v+h
    return q*x+z+v, x, h, v


def forward(q, k, l, n, x):
    """Map formal (n,x) to (x3,h3) ignoring the floor restrictions."""
    for digit in (q, q+k, q+k+l):
        prev, x = x, n-digit*x
    return x, prev-x


def check_pair(n, x):
    digits, states = unroll(n, x)
    if len(digits) < 3:
        return len(digits)
    q, b, c = digits[:3]
    k, l = b-q, c-b
    h, v, w = (a-b for a, b in zip(states, states[1:4]))
    z, y = states[2:4]
    assert reconstruct(q, k, l, y, w) == (n, x, h, v)
    assert forward(q, k, l, n, x) == (y, w)
    assert b*v == l*z-w
    # q2*v/z = k*v/h + (k*v + (k-1)*v^2/h)/z
    assert h*b*v == k*v*z+k*h*v+(k-1)*v*v
    if len(digits) > 3:
        assert c*w == (digits[3]-c)*y-(y-states[4])
    return len(digits)


def band_counts(lo, hi, t):
    """Check both dilations and run counts without any asymptotic constants."""
    max_primitive = [0]*hi
    counts = dict(denominators=hi-lo, sum_max=0, sum_max_primitive=0,
                  sum_divisor_bound=0, primitive_pairs=0, pairs=0,
                  pairs_three=0, pairs_four=0)
    runs = {j: 0 for j in range(2, 6)}
    for n in range(1, hi):
        length, primitive = [0]*(n+1), [0]*(n+1)
        for x in range(1, n+1):
            r = n % x
            length[x] = 1+length[r]
            primitive[x] = int(gcd(n, x) == 1)+primitive[r]
            if n < lo:
                continue
            counts['pairs'] += 1
            layers = check_pair(n, x)
            counts['pairs_three'] += layers >= 3
            counts['pairs_four'] += layers >= 4
            if gcd(n, x) != 1:
                continue
            counts['primitive_pairs'] += 1
            a = 1 << (x.bit_length()-1)
            y = x
            for j in range(1, 6):
                z = n % y
                if (y-z)*t > a:
                    break
                if j >= 2:
                    runs[j] += 1
                if not z:
                    break
                y = z
        max_primitive[n] = max(primitive)
        if n >= lo:
            bound = sum(max_primitive[d] for d in range(1, n+1) if n % d == 0)
            assert max(length) <= bound
            counts['sum_max'] += max(length)
            counts['sum_max_primitive'] += max_primitive[n]
            counts['sum_divisor_bound'] += bound
    counts.update(lo=lo, hi_exclusive=hi, threshold_divisor=t,
                  primitive_runs={str(j): runs[j] for j in runs})
    return counts


def check_powers():
    """Endpoint checks in powers of T. Each inequality is affine on its interval."""
    checks = []
    for j, d in ((2, 0), (2, Fraction(1, 6)),
                 (1, Fraction(1, 6)), (1, Fraction(1, 4))):
        d = Fraction(d)
        m = 1+4*d
        r = 3-d
        v = (m-d)/2
        ds = [d*2**i for i in range(j)]
        z = 2+sum(e-m/2 for e in ds)
        wanted = 2**j*d
        assert z-d >= wanted and z <= m-wanted and v >= wanted
        assert 3*r-2+m-d == 8
        boxes = [(r+(1-d)/2, r-(1+d)/2, d)]
        for e in ds:
            for b in (Fraction(0), d):
                boxes.append((r+Fraction(1, 2)-b-e, r+e-Fraction(1, 2), b))
        for c, w, b in boxes:
            assert r <= c <= r+Fraction(1, 2)
            assert c-1 <= w <= r-d and w < r
            assert w >= r-(1+d)/2 and w >= Fraction(17, 8)
            assert c+w == 2*r-b and c+r <= 2*w+2 and r+w >= 4
        checks.append(dict(stages=j, D=str(d), Z_min=str(z-d), Z_max=str(z),
                           V_min=str(v), desired_saving=str(wanted)))
    for a in (3, 4):
        r = 7-a
        assert max(a-3, 2-r, -1, r-3) <= 1
    for j, left, right in ((4, Fraction(17, 4), 5), (5, 5, 6)):
        assert right-j <= 1 and j*(7-left)-(j-1) <= 8
    return checks


def report():
    return dict(powers_of_T=check_powers(),
                bands=[band_counts(a, 2*a, t)
                       for a, t in ((16, 2), (64, 2), (128, 2), (256, 2), (512, 6), (1024, 7))])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2, sort_keys=True))
