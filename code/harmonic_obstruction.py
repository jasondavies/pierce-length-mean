"""Exact finite checks for the CRT amplification of odd ancestor counts.

This is the earlier construction, now superseded in the paper by the stronger
large-prime argument. These computations check the finite
averaging identity and the arithmetic construction; they do not replace the
argument that the resulting lower bound diverges.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod
import json

from odd_visit_weights import OddVisitWeights


def odd_primes_below(bound):
    return [p for p in range(3, bound, 2)
            if all(p % d for d in range(3, 1+int(p**0.5), 2))]


class Amplification:
    def __init__(self, cutoff):
        if not 4 <= cutoff <= 12:
            raise ValueError('finite verification range is 4..12')
        self.cutoff = cutoff
        self.engine = OddVisitWeights(cutoff)
        self.period = self.engine.periods[cutoff]
        self.primes = odd_primes_below(cutoff)
        self.units = [u for u in range(self.period) if gcd(u, self.period) == 1]
        self.density = Fraction(len(self.units), self.period)
        self.values = [self.engine.count(cutoff, r, 0) for r in range(self.period)]
        self.class_mean = lru_cache(None)(self._class_mean)

    def _class_mean(self, common_divisor):
        return Fraction(sum(self.values[common_divisor*u % self.period] for u in self.units), len(self.units))

    def mean_at(self, multiplier):
        return self.class_mean(gcd(multiplier, self.period))

    def amplitude(self, exponents):
        """A(D): asymptotic averaged branch count per unit of large cutoff."""
        if len(exponents) != len(self.primes) or min(exponents) < 0:
            raise ValueError('need a nonnegative exponent for each small prime')
        total = Fraction()
        for t in product(*(range(e+1) for e in exponents)):
            divisor = prod(p**j for p, j in zip(self.primes, t))
            remaining = prod(p**(e-j) for p, e, j in zip(self.primes, exponents, t))
            total += self.mean_at(remaining)/divisor
        return self.density*total/2

    def composite_product(self):
        return prod((Fraction(a+1, a) for a in range(3, self.cutoff, 2)
                     if a not in self.primes), start=Fraction(1))

    def finite_average(self, cap):
        """Truncate each random small-prime valuation at cap, without renormalizing."""
        partial = Fraction()
        # Write e=j+t in the proof's nonnegative double sum.
        for j in product(range(cap+1), repeat=len(self.primes)):
            multiplier = prod(p**v for p, v in zip(self.primes, j))
            weight = prod((sum((Fraction(1, p**(2*t)) for t in range(cap-v+1)), Fraction())
                           for p, v in zip(self.primes, j)), start=Fraction(1))
            partial += self.mean_at(multiplier)*weight/multiplier
        partial *= self.density**2/2
        missing_probability = 1-prod((1-Fraction(1,p**(cap+1)) for p in self.primes), start=Fraction(1))
        error = Fraction(max(self.values), 2)*missing_probability
        target = self.composite_product()
        assert partial <= target <= partial+error
        def pair(x):
            return dict(numerator=x.numerator, denominator=x.denominator)
        return dict(cutoff=self.cutoff, period=self.period, valuation_cap=cap,
                    mean_odd_ancestors=pair(Fraction(sum(self.values), self.period)),
                    composite_product=pair(target), partial_average=pair(partial),
                    remainder_upper=pair(error))

    def crt_example(self, large_cutoff, exponents, unit):
        if large_cutoff <= self.cutoff or gcd(unit, self.period) != 1:
            raise ValueError('need a larger cutoff and a unit residue')
        d = prod(p**e for p, e in zip(self.primes, exponents))
        rough_lcm = lcm(*(b for b in range(1, large_cutoff, 2)
                          if gcd(b, self.period) == 1))
        factor = unit*pow(rough_lcm, -1, self.period) % self.period
        difference = d*rough_lcm*factor
        branch_sum = 0
        allowed = []
        for a in range(self.cutoff, large_cutoff):
            if a % 2 == 0:
                continue
            rough = a
            for p in self.primes:
                while rough % p == 0:
                    rough //= p
            smooth = a//rough
            if d % smooth == 0:
                assert difference % a == 0
                child = difference//a
                assert child % self.period == (d//smooth)*unit*pow(rough,-1,self.period) % self.period
                branch_sum += self.values[child % self.period]
                allowed.append(a)
        engine = OddVisitWeights(large_cutoff)
        count = engine.count(large_cutoff, (1-difference) % engine.moduli[large_cutoff], 0)
        assert count >= 1+branch_sum
        return dict(small_cutoff=self.cutoff, large_cutoff=large_cutoff,
                    exponents=exponents, unit=unit, smooth_parameter=d,
                    rough_lcm=rough_lcm, difference=difference, root=1-difference,
                    selected_digits=allowed, selected_branch_lower=1+branch_sum,
                    actual_odd_ancestor_count=count)


def certificates():
    return dict(averages=[Amplification(q).finite_average(5) for q in (6,8,10,12)],
                crt=Amplification(10).crt_example(64, (1,1,1), 1))


if __name__ == '__main__':
    print(json.dumps(certificates(), indent=2))
