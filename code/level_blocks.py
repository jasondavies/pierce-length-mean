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
    if not 2 <= max_level <= 11:
        raise ValueError('implemented reproduction range is 2..11')
    for level in range(2, max_level+1):
        engine = AncestorPolynomials((1 << level)//3)
        law = engine.entrance_law(level)
        yield from cumulative_rows(level, law)
        engine.count.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_level', type=int, nargs='?', default=11)
    args = parser.parse_args()
    if not 2 <= args.max_level <= 11:
        parser.error('implemented reproduction range is 2..11')
    writer = None
    for row in rows(args.max_level):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
