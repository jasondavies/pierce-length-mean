"""Small exact checks for research/drafts/sections/uncapped.tex, using integer residual coordinates."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import gcd, prod, lcm

from universal import overlap, push
from windows import subsets


def route(n, word, x):
    """Update actual coordinates at fixed digits, even outside the real interval."""
    ns = [n]
    xs = [x]
    hs = []
    for a in word:
        h = gcd(n, a)
        n //= h
        x = n - a//h * x
        hs.append(h)
        xs.append(x)
        ns.append(n)
    return ns, xs, tuple(hs)


def divisor_check(n, word, x):
    """Check the sums over d at every reverse step, including released primes."""
    ns, xs, hs = route(n, word, x)
    choices = []
    released = higher = 0
    for i, (a, h) in enumerate(zip(word, hs)):
        b = a//h
        d0 = 1 << (a.bit_length()-1)
        ds = [d for d in range(1, 2*d0//h + 1) if xs[i] % d == 0 and gcd(ns[i+1], d) == 1]
        choices.append(ds)
        row = set()
        for c in range(d0, 2*d0):
            if gcd(c, ns[i]) != h or (ns[i+1] - xs[i+1]) % (c//h):
                continue
            common = gcd(c//h, b)
            remaining = c//h//common
            assert remaining in ds and b % common == 0
            assert (common, remaining) not in row
            row.add((common, remaining))
        assert len(row) > 0
    tests = 0
    for ds in product(*choices):
        gs = [ds[0]] if ds else []
        for i in range(1, len(ds)):
            d = ds[i]
            g = gcd(d, xs[i-1])
            assert ns[i] % g == 0
            gs.append(g)
            e = d//g
            assert gcd(e, xs[i-1]//g) == 1
            assert (word[i-1]*(xs[i-1]//g) - ns[i-1]//g) % e == 0
            if g > 1:
                released += 1
            if gcd(g, e) > 1:
                higher += 1
        assert all(gcd(a, b) == 1 for a, b in combinations(gs, 2))
        assert x % prod(gs) == 0
        tests += 1
    return tests, released, higher


def density_check(n, lo, hi, j):
    """Compute the reverse probabilities and the L2 bound for each removal list."""
    rows = defaultdict(list)
    for w in combinations(range(lo, hi), j):
        den, xs, factors = route(n, w, 0)
        m = prod(w)//prod(factors)
        assert push(n, w)[0] == m
        assert xs[-1] % m == (push(n, w)[1] * den[-1]) % m
        rows[factors].append((w, den, m, xs[-1] % m))
    bins = {a.bit_length() for a in range(lo, hi)}
    periods = 0
    mass = Q()
    energy = upper = Q()
    maximum = Q()
    for factors, words in rows.items():
        # Reverse tests can use unsuccessful branches too. Their probabilities
        # depend on z modulo the products of the permitted multipliers.
        options = []
        for i, h in enumerate(factors):
            options.append([a for a in range(lo, hi) if gcd(a, n//prod(factors[:i])) == h])
        period = prod(lcm(*(a//h for a in opts)) for h, opts in zip(factors, options))
        assert period < 400000
        coeff = Q(lo, hi * prod(factors))
        squares = total = estimate = 0
        for z in range(period):
            reverse = Q()
            count = 0
            for w, ns, b, phase in words:
                if (z - phase) % b:
                    continue
                point = z
                reciprocal = 1
                for i in reversed(range(j)):
                    u = ns[i+1] - point
                    width = w[i].bit_length()
                    choices = [a for a in options[i] if a.bit_length() == width
                               and u % (a//factors[i]) == 0]
                    assert w[i] in choices
                    reciprocal *= len(bins) * len(choices)
                    point = u // (w[i]//factors[i])
                assert route(n, w, point)[1][-1] == z
                reverse += Q(1, reciprocal)
                estimate += reciprocal
                count += 1
            assert reverse <= 1
            maximum = max(maximum, reverse)
            total += count
            squares += count**2
        assert squares == period * sum(Q(overlap((m, c), (d, e)), m*d)
                                       for _, _, m, c in words for _, _, d, e in words)
        assert squares <= estimate
        mass += coeff * total/period
        energy += prod(factors)*coeff**2 * squares/period
        upper += prod(factors)*coeff**2 * estimate/period
        periods += period
    assert mass == sum(Q(lo, hi*prod(w)) for w in combinations(range(lo, hi), j))
    return dict(n=n, lo=lo, hi=hi, j=j, lists=len(rows), tested_residues=periods,
                mass=str(mass), weighted_energy=str(energy), reverse_bound=str(upper),
                largest_reverse_mass=str(maximum))


def adaptive(cells, word, threshold):
    """Split the selected digits at stopping cells, retaining the final incomplete block."""
    start = cells[0]
    records = []
    for left, right in zip(cells, cells[1:]):
        block = tuple(a for a in word if start <= a < right)
        if len(block) >= threshold or right == cells[-1]:
            records.append((start, right, block))
            start = right
    return records


def advance(cells, n, threshold):
    """Real stopped prefixes, explicitly indexed by count of completed blocks."""
    queue = Counter({(cells[0], n, (), ()): Q(1)})
    final = Counter()
    layer_masses = []
    while queue:
        layer_masses.append(sum(queue.values()))
        new = Counter()
        for (start, den, stops, labels), weight in queue.items():
            i = cells.index(start)
            for left, right in zip(cells[i:], cells[i+1:]):
                for word in subsets(start, right):
                    if len(word) < threshold and right != cells[-1]:
                        continue
                    if sum(a < left for a in word) >= threshold:
                        continue
                    ns, _, hs = route(den, word, 0)
                    key = (right, ns[-1], stops+(right,), labels+tuple(h == 1 for h in hs))
                    where = final if right == cells[-1] else new
                    where[key] += weight * Q(start, right*prod(word))
        queue = new
    assert max(layer_masses) <= 1
    assert sum(final.values()) == 1
    reference = Counter()
    for w in subsets(cells[0], cells[-1]):
        ns, _, hs = route(n, w, 0)
        stops = tuple(r for _, r, _ in adaptive(cells, w, threshold))
        reference[cells[-1], ns[-1], stops, tuple(h == 1 for h in hs)] += Q(
            cells[0], cells[-1]*prod(w))
    assert reference == final
    return dict(n=n, cells=cells, threshold=threshold, outcomes=len(final),
                active_masses=list(map(str, layer_masses)))


def report():
    stats = Counter()
    for n in (2, 6, 8, 10, 12, 18, 30, 60):
        for w in combinations(range(1, 10), 3):
            for x in range(36):
                tested, released, higher = divisor_check(n, w, x)
                stats.update(inputs=1, lists=tested, new_primes=released, extra_powers=higher)
    return dict(divisor_checks=dict(stats),
                reverse=[density_check(n, 1, 6, 2) for n in (6, 8, 10, 60, 121)],
                stopping=[advance([1, 2, 5, 7, 8, 12], 120, m) for m in (1, 2, 4)])


if __name__ == "__main__":
    print(json.dumps(report(), sort_keys=True, indent=2))
