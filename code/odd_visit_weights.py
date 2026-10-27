"""Exact probabilities of visiting an odd part, combining all valuations.

Residues below are witnesses found by finite search, not claims of global
optimality. Their counts and realizations are recomputed with integer arithmetic.
"""
from functools import lru_cache
from fractions import Fraction
import json

from level_blocks import AncestorPolynomials

SEEDS = [
    (8, 29), (12, 1079), (16, 1033876), (20, 373908335),
    (24, 255670630925), (32, 162195636845661071),
    (48, 884225473843563073458022026869),
    (64, 64864367005567506712267995007308177566118634),
    (80, 156274047272622948554205995720453815873010670827466874649),
]


class OddVisitWeights:
    def __init__(self, max_quotient):
        engine = AncestorPolynomials(max_quotient)
        self.moduli = engine.moduli
        self.digits = engine.digits
        self.periods = [1]*(max_quotient+1)
        for q in range(2, max_quotient+1):
            a = q-1
            self.periods[q] = self.periods[q-1]*(a if a % 2 else 1)
        self.count = lru_cache(maxsize=100000)(self._count)

    def _count(self, q, residue, budget):
        """Number of prefixes whose total exponent gain is at most budget."""
        result = 1
        for a in range(1, q):
            v, u, inverse_two = self.digits[a]
            if v > budget or (1-residue) % u:
                continue
            child = ((1-residue)//u*inverse_two) % self.moduli[a]
            result += self.count(a, child, budget-v)
        return result

    def terms(self, q, residue):
        return tuple(self.count(q >> v, ((1 << v)*residue) % self.moduli[q >> v], v)
                     for v in range(q.bit_length()))

    def weight(self, q, residue):
        return sum(self.terms(q, residue))

    def witness(self, q, residue):
        period = self.periods[q]
        k = (4*period*q*(q+1)).bit_length()
        n = 1 << k
        a = residue*n % period
        if a % 2 == 0:
            a += period
        mu = a+((n//q-a)//(2*period))*(2*period)
        assert mu > 1 and mu % 2 and n//mu == q
        assert mu*pow(n, -1, period) % period == residue % period
        terms = self.terms(q, residue)
        total = sum(terms)
        scaled = Fraction(mu*total, n)
        return dict(quotient=q, residue=residue, period=period,
                    exponent=k, odd_numerator=mu,
                    ancestors_by_valuation=terms, visiting_inputs=total,
                    scaled_probability=dict(numerator=scaled.numerator,
                                            denominator=scaled.denominator))


def direct_inverse_counts(k, mu):
    """Enumerate all physical ancestors and check their forward trajectories."""
    n = 1 << k
    q = n//mu
    seen = set()
    counts = []
    for v in range(q.bit_length()):
        before = len(seen)
        stack = [mu << v]
        while stack:
            m = stack.pop()
            assert m not in seen
            seen.add(m)
            for digit in range(1, n//m):
                if (n-m) % digit == 0:
                    parent = (n-m)//digit
                    assert divmod(n, parent) == (digit, m)
                    stack.append(parent)
        counts.append(len(seen)-before)
    for b in seen:
        m = b
        while m and m//(m & -m) != mu:
            m = n % m
        assert m
    return tuple(counts)


def witnesses():
    engine = OddVisitWeights(max(q for q, _ in SEEDS))
    rows = []
    for q, r in SEEDS:
        row = engine.witness(q, r)
        assert direct_inverse_counts(row['exponent'], row['odd_numerator']) == row['ancestors_by_valuation']
        rows.append(row)
    return rows


if __name__ == '__main__':
    print(json.dumps(witnesses(), indent=2))
