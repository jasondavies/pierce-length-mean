"""Exact counts of odd length-two and length-three dyadic trajectories.

The reverse divisor graph avoids enumerating a grid of size 2**k. The CLI
requires SymPy for integer factorization. Its factors are checked for primality
and multiplied back; the limit k <= 64 keeps primality tests in SymPy's
deterministic range. A different divisor backend can be passed by tests.
"""
import argparse
import csv
from functools import lru_cache
from math import prod
import sys


@lru_cache(maxsize=4096)
def checked_divisors(n):
    from sympy import factorint, isprime
    if not 1 <= n < (1 << 64):
        raise ValueError("factorization argument must be between 1 and 2^64-1")
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    if prod(p**e for p, e in factors.items()) != n:
        raise ArithmeticError("factorization product mismatch")
    if any(e < 1 or not isprime(p) for p, e in factors.items()):
        raise ArithmeticError("factorization contains an invalid prime power")
    ds = [1]
    for p, e in factors.items():
        ds = [d*p**j for d in ds for j in range(e+1)]
    return tuple(sorted(ds))


def short_counts(max_k, divisors=checked_divisors):
    """Return (length-two state sets, length-three odd-state counts).

    Every state has a unique forward successor, so distinct reverse targets
    cannot count the same length-three parent. This justifies counting parents
    without retaining all length-three states.
    """
    if not 1 <= max_k <= 64:
        raise ValueError("max_k must be between 1 and 64")
    second = [set() for _ in range(max_k+1)]
    for h in range(1, max_k+1):
        for d in divisors((1 << h)-1):
            if d > 1:
                for v in range(min(max_k-h, d.bit_length()-1)+1):
                    second[h+v].add(d)
    third = [0]*(max_k+1)
    for h in range(1, max_k+1):
        for mu in second[h]:
            a = (1 << h)-mu
            # A parent d=a/u must satisfy d>mu even when v=0. When the
            # complementary divisor u has a small range, trial division
            # avoids factoring the much larger integer a.
            upper_u = (a-1)//mu
            if upper_u <= 2000:
                parents = [a//u for u in range(1, upper_u+1, 2) if a % u == 0]
            else:
                parents = [d for d in divisors(a) if d > mu]
            for d in parents:
                max_v = ((d-1)//mu).bit_length()-1
                for v in range(min(max_k-h, max_v)+1):
                    third[h+v] += 1
    return second, third


def rows(max_k):
    second, third = short_counts(max_k)
    old_second = 0
    for k in range(1, max_k+1):
        yield dict(k=k, odd_length2=len(second[k]), odd_length3=third[k],
                   total_length2_previous=old_second,
                   cap4_margin=len(second[k])+third[k]-old_second-(k-1))
        old_second += len(second[k])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_k", type=int, nargs="?", default=64)
    args = parser.parse_args()
    if not 1 <= args.max_k <= 64:
        parser.error("max_k must be between 1 and 64")
    writer = None
    for row in rows(args.max_k):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)


if __name__ == "__main__":
    main()
