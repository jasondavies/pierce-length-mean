"""Exact finite checks for the initial range of the uniform mean theorem."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, prod
import unittest

from uniform_mean import words


def path(n, u, z):
    """The unreduced residue coordinates are allowed to have either sign."""
    ns, zs, hs = [n], [z], []
    for a in u:
        h = gcd(a, n)
        n //= h
        z = n - (a//h)*z
        hs.append(h)
        ns.append(n)
        zs.append(z)
    return ns, zs, tuple(hs)


def divisor_counts(u, ns, zs, hs):
    """Check the local injection and enumerate all possible auxiliary divisors."""
    options = []
    for i, a in enumerate(u):
        h = hs[i]
        b = a//h
        ds = set(d for d in range(1, a+1) if zs[i] % d == 0 and
                 gcd(d, ns[i+1]) == 1)
        options.append(ds)
        pairs = set()
        for c in range(1, b+1):
            if gcd(c, ns[i+1]) != 1 or (ns[i+1]-zs[i+1]) % c:
                continue
            t = gcd(c, b)
            assert b % t == 0 and c//t in ds
            assert (t, c//t) not in pairs
            pairs.add((t, c//t))
        assert (b, 1) in pairs
    total = released = 0
    for ds in product(*options):
        gs = [ds[0]] if ds else []
        for i in range(1, len(u)):
            g = gcd(zs[i-1], ds[i])
            e = ds[i]//g
            gs.append(g)
            released += int(gcd(g, e) > 1)
            assert ns[i] % g == 0 and ns[i-1] % g == 0
            assert gcd(zs[i-1]//g, e) == 1
            assert (u[i-1]*(zs[i-1]//g)-ns[i-1]//g) % e == 0
        assert all(gcd(a, b) == 1 for a, b in combinations(gs, 2))
        assert zs[0] % prod(gs) == 0
        total += 1
    return total, released


def reverse(n, stop, length):
    """Compute the two sides of Cauchy-Schwarz for every endpoint of one period."""
    histories = defaultdict(list)
    for u in combinations(range(1, stop), length):
        ns, zs, hs = path(n, u, 0)
        p = prod(u)//prod(hs)
        histories[hs].append((u, ns, p, zs[-1] % p))
    harmonic = sum(Q(1, i) for i in range(1, stop+1))
    checked = 0
    for hs, entries in histories.items():
        choices = [[a for a in range(1, stop) if gcd(n//prod(hs[:i]), a) == h]
                   for i, h in enumerate(hs)]
        period = prod(lcm(*(a//h for a in row)) for row, h in zip(choices, hs))
        observed = 0
        for z in range(period):
            seen = inverse_mass = 0
            mass = Q()
            for u, ns, p, phase in entries:
                if (z-phase) % p:
                    continue
                seen += 1
                x = z
                inverse = 1
                for i in reversed(range(length)):
                    y = ns[i+1]-x
                    rivals = [b for b in range(1, stop+1)
                              if gcd(b, ns[i+1]) == 1 and y % b == 0]
                    b = u[i]//hs[i]
                    rank = rivals.index(b)+1
                    x = y//b
                    divisors = sum(1 for d in range(1, u[i]+1)
                                   if gcd(d, ns[i+1]) == 1 and x % d == 0)
                    tau = sum(1 for d in range(1, u[i]+1) if u[i] % d == 0)
                    assert rank <= divisors*tau
                    inverse *= rank
                assert path(n, u, x)[1][-1] == z
                mass += Q(1, inverse)
                inverse_mass += inverse
            assert mass <= harmonic**length
            assert seen**2 <= mass*inverse_mass
            observed += seen**2
            checked += 1
        # Independently evaluate the second moment by pairwise CRT.
        target = sum(period//lcm(p, q) for _, _, p, y in entries
                     for _, _, q, z in entries if (y-z) % gcd(p, q) == 0)
        assert observed == target
    return checked


def bins(n, edges):
    """Use a small varying denominator and classify every list of exceptional bins.

    One digit is regular exactly when h <= 2 and the digit is not a multiple of 5.
    These small tests model the dependence of the actual test on the entry state.
    """
    direct = Counter()
    for u in words(edges):
        ns, _, hs = path(n, u, 0)
        affected = []
        for i, (a, b) in enumerate(zip(edges, edges[1:])):
            selected = tuple(x for x in u if a <= x < b)
            if len(selected) > 1 or any(x % 5 == 0 or hs[u.index(x)] > 2 for x in selected):
                affected.append((i, selected))
        direct[tuple(affected), ns[-1], len(u)] += Q(1, edges[-1]*prod(u))

    pieces = Counter({((), n, 0): Q(1)})
    possible = Q(1)
    for i, (a, b) in enumerate(zip(edges, edges[1:])):
        after = Counter()
        enlarged = Q()
        for u in words((a, b)):
            mass = Q(a, b*prod(u))
            bad = len(u) > 1 or any(x % 5 == 0 or gcd(n, x) > 2 for x in u)
            if bad:
                enlarged += mass
            for (affected, d, count), p in pieces.items():
                ns, _, hs = path(d, u, 0)
                exceptional = len(u) > 1 or any(x % 5 == 0 or h > 2 for x, h in zip(u, hs))
                assert not exceptional or bad
                added = ((i, u),) if exceptional else ()
                after[affected+added, ns[-1], count+len(u)] += p*mass
        possible *= 1+enlarged
        pieces = after
    assert direct == pieces and sum(direct.values()) == 1
    locations = {affected for affected, _, _ in direct}
    cost = sum(prod(Q(edges[i], edges[i+1]*prod(u)) for i, u in affected)
               for affected in locations)
    assert cost <= possible
    return len(locations)


class InitialRangeTests(unittest.TestCase):
    def test_general_progression(self):
        total = common = 0
        for n in (1, 2, 18, 30, 45, 72, 105, 120, 257):
            for u in combinations(range(1, 13), 3):
                for x in (-180, -6, -1, 0, 1, 2, 6, 13, 30, 36, 60):
                    count, repeated = divisor_counts(u, *path(n, u, x))
                    total += count
                    common += repeated
        self.assertGreater(total, 50000)
        self.assertGreater(common, 0)

    def test_second_moment(self):
        checked = 0
        for n in (1, 8, 15, 24, 31, 36, 210):
            for j in range(4):
                checked += reverse(n, 5, j)
        self.assertGreater(checked, 3000)

    def test_exceptional_bins(self):
        for n in (1, 6, 8, 15, 60, 252, 257, 2310):
            for edges in ((1, 3, 5, 8, 10), (1, 2, 5, 6, 10, 12)):
                self.assertGreater(bins(n, edges), 5)

    def test_short_length_cover(self):
        # The inverse interval is closed in the short-count argument.
        for n in range(1, 151):
            for start in range(1, n+1):
                digits, x = [], start
                while x:
                    a, x = divmod(n, x)
                    digits.append(a)
                for stop in (2, 3, 5, 12):
                    u = [a for a in digits if a < stop]
                    r = start
                    for a in u:
                        r = n-a*r
                    self.assertTrue(0 <= r*stop <= n)
                    y = Q(r, n)
                    for a in reversed(u):
                        y = (1-y)/a
                    self.assertEqual(y, Q(start, n))


if __name__ == '__main__':
    unittest.main()
