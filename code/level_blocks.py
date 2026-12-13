"""Exact entrance laws for stretches at a fixed dyadic denominator exponent.

For a reduced state (K, mu), an odd quotient preserves K and an even
quotient decreases it. A block counts nonterminal visits at one K, including
its exiting even-quotient division if there is one. The algorithm enumerates
all possible earlier dyadic states, for every original exponent k, using
residues modulo the odd part of a factorial. It does not assume a random
remainder distribution. All counts and comparisons are integer-exact.
"""
import argparse
from collections import Counter
import csv
import json
from functools import lru_cache
from fractions import Fraction
import sys


def block_length(level, odd_numerator):
    if level < 2 or not (1 < odd_numerator < 1 << level and odd_numerator % 2):
        raise ValueError('expected a nonterminal reduced dyadic state')
    n = 1 << level
    result = 0
    while odd_numerator > 1:
        q, remainder = divmod(n, odd_numerator)
        result += 1
        if q % 2 == 0:
            break
        odd_numerator = remainder
    return result


class AncestorPolynomials:
    """Count dyadic inverse prefixes by the increase in denominator exponent.

    M[q] is the odd part of (q-1)!. A state with current quotient q is
    represented by its dyadic rational value modulo M[q]. The bounded cache
    changes only memory/runtime; eviction never truncates the search.
    """
    def __init__(self, max_quotient, cache_size=200000):
        if max_quotient < 1:
            raise ValueError('expected a positive quotient bound')
        self.moduli = [1]*(max_quotient+1)
        for q in range(2, max_quotient+1):
            a = q-1
            self.moduli[q] = self.moduli[q-1]*(a//(a & -a))
        self.digits = [None]
        for a in range(1, max_quotient):
            v = (a & -a).bit_length()-1
            u = a >> v
            self.digits.append((v, u, pow(1 << v, -1, self.moduli[a])))
        self.count = lru_cache(maxsize=cache_size)(self._count)

    def _count(self, q, residue):
        result = [1]  # The empty inverse prefix.
        for a in range(1, q):
            v, u, inverse_two = self.digits[a]
            if (1-residue) % u:
                continue
            child = ((1-residue)//u*inverse_two) % self.moduli[a]
            polynomial = self.count(a, child)
            if len(result) < len(polynomial)+v:
                result.extend([0]*(len(polynomial)+v-len(result)))
            for h, count in enumerate(polynomial):
                result[h+v] += count
        return tuple(result)

    def entrance_law(self, level):
        """Map (initial reduced exponent, block length) to number of inputs.

        At exponent level itself, every nonterminal odd numerator is an entry.
        A preceding step into this level from a higher exponent must have an
        even quotient. After that first reverse step, any smaller quotient is
        allowed. This avoids counting an input once for each visit in its block.
        """
        if level < 2 or (1 << level)//3 >= len(self.moduli):
            raise ValueError('level exceeds the configured quotient bound')
        law = Counter()
        for mu in range(3, 1 << level, 2):
            length = block_length(level, mu)
            q = (1 << level)//mu
            modulus = self.moduli[q]
            residue = mu*pow(1 << level, -1, modulus) % modulus
            law[level, length] += 1
            for a in range(2, q, 2):
                v, u, inverse_two = self.digits[a]
                if (1-residue) % u:
                    continue
                child = ((1-residue)//u*inverse_two) % self.moduli[a]
                for h, count in enumerate(self.count(a, child)):
                    if count:
                        law[level+v+h, length] += count
        return law


def cumulative_rows(level, law):
    """Actual entry counts for each k, ending at the final possible ancestor.

    Every later k has exactly the same counts: all numerators merely acquire
    a common power of two. Ratios are reported as fractions as well as floats.
    """
    histogram = Counter()
    initial = Counter({j: count for (h, j), count in law.items() if h == level})
    base = sum(initial.values())
    for k in range(level, max(h for h, _ in law)+1):
        histogram.update({j: count for (h, j), count in law.items() if h == k})
        entries = sum(histogram.values())
        visits = sum(j*count for j, count in histogram.items())
        mean = Fraction(visits, entries)
        cdf = initial_cdf = 0
        stochastically_dominated = True
        for j in range(max(initial)+1):
            cdf += histogram[j]
            initial_cdf += initial[j]
            if cdf*base < initial_cdf*entries:
                stochastically_dominated = False
        yield dict(level=level, original_exponent=k, entries=entries,
                   nonterminal_visits=visits, conditional_mean=str(mean),
                   conditional_mean_decimal=float(mean),
                   dominated_by_initial_block=int(stochastically_dominated))


def rows(max_level):
    if not 2 <= max_level <= 12:
        raise ValueError('implemented reproduction range is 2..12')
    for level in range(2, max_level+1):
        engine = AncestorPolynomials((1 << level)//3)
        law = engine.entrance_law(level)
        yield from cumulative_rows(level, law)
        engine.count.cache_clear()


def forward_entry_histogram(original_exponent, level, *, odd_only=True):
    """Exhaustive forward check; intended for small exponents only."""
    if not 2 <= level <= original_exponent:
        raise ValueError('expected 2 <= level <= original exponent')
    n = 1 << original_exponent
    histogram = Counter()
    for b in range(1, n+1, 2 if odd_only else 1):
        m, count = b, 0
        while m:
            remainder = n % m
            if remainder:
                current = original_exponent-((m & -m).bit_length()-1)
                if current < level:
                    break
                count += current == level
            m = remainder
        if count:
            histogram[count] += 1
    return histogram


def entry_counterexamples():
    """Exact counterexamples to monotonicity after conditioning on odd inputs."""
    def pair(x):
        return dict(numerator=x.numerator, denominator=x.denominator)

    def row(k, level, odd_only=True):
        histogram = forward_entry_histogram(k, level, odd_only=odd_only)
        entries = sum(histogram.values())
        visits = sum(j*n for j, n in histogram.items())
        return dict(original_exponent=k, level=level,
                    histogram=dict(sorted(histogram.items())),
                    entries=entries, nonterminal_visits=visits,
                    mean=pair(Fraction(visits, entries)),
                    cdf_at_two=pair(Fraction(sum(n for j, n in histogram.items() if j <= 2), entries)))

    mean_rows = [row(k, 8) for k in (12, 13)]
    mean_increase = Fraction(**mean_rows[1]['mean'])-Fraction(**mean_rows[0]['mean'])
    cdf_rows = [row(k, 7) for k in (9, 10)]
    cdf_decrease = Fraction(**cdf_rows[0]['cdf_at_two'])-Fraction(**cdf_rows[1]['cdf_at_two'])
    assert mean_increase == Fraction(205, 48443) > 0
    assert cdf_decrease == Fraction(18, 1643) > 0
    return dict(odd_input_mean_increase=dict(rows=mean_rows, increase=pair(mean_increase)),
                odd_input_cdf_decrease=dict(rows=cdf_rows, decrease=pair(cdf_decrease)),
                unconditioned_mean_comparison=[row(k, 8, odd_only=False) for k in (12, 13)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_level', type=int, nargs='?', default=12)
    parser.add_argument('--counterexamples', action='store_true')
    args = parser.parse_args()
    if args.counterexamples:
        print(json.dumps(entry_counterexamples(), indent=2))
        return
    if not 2 <= args.max_level <= 12:
        parser.error('implemented reproduction range is 2..12')
    writer = None
    for row in rows(args.max_level):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
