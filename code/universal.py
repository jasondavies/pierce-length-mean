"""Exact finite checks for the gcd and residue calculations in universal.tex.

Counts here include the terminal division when the digit is below the cutoff.
The comparison of the two local experiments uses the reference grid atom A/n.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, lcm, prod

from reverse_coding import prefix
from windows import subsets


def divide(n, m, stop):
    """Use the current denominator and remove only the gcd of each digit."""
    digits, removed = [], 1
    while m and n // m < stop:
        a = n // m
        h = gcd(n, a)
        n //= h
        m = n - (a // h) * m
        digits.append(a)
        removed *= h
    return tuple(digits), removed, m


def push(n, word, residue=(1, 0)):
    """An input is uniform on one class (modulus, phase) free at n."""
    modulus, phase = residue
    if gcd(n, modulus) != 1:
        raise ValueError("a density can only use primes absent from n")
    for a in word:
        h = gcd(n, a)
        modulus *= a // h
        phase = (1 - a * phase) % modulus
        n //= h
    return modulus, phase


def overlap(c1, c2):
    m, x = c1
    d, y = c2
    g = gcd(m, d)
    return g * int((x - y) % g == 0)


def suffix_checks():
    pairs = 0
    different = 0
    merged = 0
    nonzero = 0
    for n1, n2 in product((1, 2, 3, 4, 6, 8, 10, 12, 15, 18), repeat=2):
        for w in subsets(2, 8):
            p = prod(w)
            t1, t2 = gcd(n1, p), gcd(n2, p)
            for u, v in (((1, 0), (1, 0)), ((5, 2), (4, 3)),
                         ((6, 2), (10, 3)), ((9, 7), (3, 1))):
                if gcd(n1, u[0]) != 1 or gcd(n2, v[0]) != 1:
                    continue
                actual = overlap(push(n1, w, u), push(n2, w, v))
                assert actual == p // lcm(t1, t2) * overlap(u, v)
                pairs += 1
                different += int(t1 != t2)
                merged += int(n1 != n2 and n1 // t1 == n2 // t2)
                nonzero += int(bool(actual))
    return dict(pairs=pairs, unequal_removals=different,
                distinct_to_equal_denominators=merged, nonzero=nonzero)


def frequency_block(n, a, d):
    """Input conductor and multiplier for an output conductor d, if present."""
    h = gcd(n, a)
    g = gcd(d, a)
    m = d // g
    if g != gcd(a // h, d) or gcd(m, n) != 1 or gcd(d, n // h) != 1:
        return None
    return m, (-a // g) % m


def count_model(n, cutoff):
    """Compute the product law by independent Bernoulli trials."""
    dist = Counter({(0, 1): Q(1)})
    for a in range(1, cutoff):
        out = Counter()
        for (j, r), probability in dist.items():
            out[j, r] += probability * Q(a, a + 1)
            out[j + 1, r * gcd(n // r, a)] += probability / (a + 1)
        dist = out
    return dist


def count_grid(n, cutoff):
    """Follow the original unreduced iteration for all initial numerators."""
    hist = Counter()
    terminated = 0
    for m in range(1, n + 1):
        word, states = prefix(n, m, cutoff)
        hist[len(word), gcd(n, prod(word))] += 1
        terminated += int(states[-1] == 0)
    return Counter({key: Q(v, n) for key, v in hist.items()}), Q(terminated, n)


def count_comparison(n, cutoff):
    grid, terminated = count_grid(n, cutoff)
    model = count_model(n, cutoff)
    keys = set(grid) | set(model)
    assert sum(model.values()) == sum(grid.values()) == 1
    return dict(n=n, cutoff=cutoff, joint_l1=str(sum(abs(model[k] - grid[k]) for k in keys)),
                model_mean=str(sum(j * p for (j, _), p in model.items())),
                grid_mean=str(sum(j * p for (j, _), p in grid.items())),
                terminated=str(terminated), number_of_factors=len({r for j, r in keys}))


def signed_labels(n, start, reset, stop):
    """Group real density differences by both counts and total factor."""
    labels = defaultdict(Counter)
    for left, right in product(subsets(start, reset), subsets(reset, stop)):
        word = left + right
        p = Q(start, stop * prod(word))
        removed = gcd(n, prod(word))
        row = labels[len(left), len(right), removed]
        row[push(n, word)] += p
        row[push(n // gcd(n, prod(left)), right)] -= p
    return {label: {res: w for res, w in row.items() if w}
            for label, row in labels.items()}


def literal_comparison(n, start, reset, stop):
    """Both grids, summed as a signed measure with reference atom weights."""
    def grid(den, lo):
        return range(1, (den - 1) // lo + 1)

    out = Counter()
    for x in grid(n, start):
        left, r, y = divide(n, x, reset)
        right, h, z = divide(n // r, y, stop)
        if 0 < z * stop < n // (r * h):
            out[len(left), len(right), r * h, z] += Q(start, n)
    for left in subsets(start, reset):
        r = gcd(n, prod(left))
        den = n // r
        atom = Q(start, reset * prod(left)) * Q(reset, den)
        for y in grid(den, reset):
            right, h, z = divide(den, y, stop)
            if 0 < z * stop < den // h:
                out[len(left), len(right), r * h, z] -= atom
    return {key: value for key, value in out.items() if value}


def local_check(n, start, reset, stop):
    """Compare literal grid paths, affine densities and full-period energies."""
    signed = literal_comparison(n, start, reset, stop)
    labels = signed_labels(n, start, reset, stop)
    residue_energy, grid_energy = Q(), Q()
    grid_l1 = sum(map(abs, signed.values()), Q())
    changed = len(signed)
    for key, row in labels.items():
        period = lcm(*(b for b, _ in row))
        scale = lcm(*(p.denominator for p in row.values()))
        coefs = {u: int(p * scale) for u, p in row.items()}
        values = [0] * period
        for (b, c), a in coefs.items():
            for x in range(c % b, period, b):
                values[x] += b * a
        assert sum(values) == 0
        pairs = sum(p * q * overlap(u, v)
                    for u, p in coefs.items() for v, q in coefs.items())
        assert sum(x * x for x in values) == pairs * period
        residue_energy += Q(pairs, scale**2)
        den = n // key[-1]
        inverse = pow(den, -1, period)
        for z in range(1, (den - 1) // stop + 1):
            val = Q(values[inverse * z % period], scale)
            assert val * Q(stop, den) == signed.pop(key + (z,), 0)
            grid_energy += Q(stop, den) * val**2
    assert not signed
    return dict(n=n, cutoffs=[start, reset, stop], components=len(labels),
                changed=changed, grid_l1=str(grid_l1), grid_energy=str(grid_energy),
                residue_energy=str(residue_energy))


def report():
    return dict(suffix=suffix_checks(),
                local=[local_check(n, 1, 4, 8) for n in (2310, 4096, 4158, 4320, 5003, 5500)],
                count=[count_comparison(n, 16)
                       for n in (4096, 4320, 5003, 27720, 65536, 65537)])


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
