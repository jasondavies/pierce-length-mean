"""Moments of the continuous valuation drift and samples on actual dyadic grids.

The continuous moments use independent digit indicators, justified by the
continuous Pierce digit law. Samples use literal integer remainder trajectories.
Neither calculation supplies a full-trajectory arithmetic drift bound.
"""
import argparse
import csv
from fractions import Fraction
from math import isqrt, log
from random import Random
import sys


def clock_moments(distance, *, odd_only=False, exact=False):
    """Yield (D, E count, E drift, E drift**2), D=0..distance."""
    if not 0 <= distance <= 24:
        raise ValueError('distance must be between 0 and 24')
    zero = Fraction() if exact else 0.0
    one = Fraction(1) if exact else 1.0
    # Prefix valuation generating function and its signed-cost marking.
    probability = [one]+[zero]*distance
    cost = [zero]*(distance+1)
    profiles = [[zero]*(distance+1) for _ in range(3)]
    for q in range(1, 1 << distance):
        bits = q.bit_length()
        top = distance-bits
        valuation = (q & -q).bit_length()-1
        reward = 1-valuation
        cp = cb = zero
        for j in range(top+1):
            cp = probability[j] if odd_only else (probability[j]+cp)/2
            cb = cost[j] if odd_only else (cost[j]+cb)/2
            profiles[0][bits+j] += cp/(q+1)
            profiles[1][bits+j] += reward*cp/(q+1)
            profiles[2][bits+j] += (reward*reward*cp+2*reward*cb)/(q+1)
        # Descending degree keeps all right-hand sides at the old prefix.
        for j in range(top, -1, -1):
            ps = probability[j-valuation] if j >= valuation else zero
            cs = cost[j-valuation] if j >= valuation else zero
            cost[j] = (q*cost[j]+cs+reward*ps)/(q+1)
            probability[j] = (q*probability[j]+ps)/(q+1)
    totals = [zero]*3
    for d in range(distance+1):
        totals = [a+row[d] for a, row in zip(totals, profiles)]
        yield d, *totals


def band_count_drift(k, numerator, distance):
    if not (1 <= numerator <= 1 << k and 0 <= distance < k):
        raise ValueError('expected a grid numerator and 0 <= distance < k')
    n = 1 << k
    count = drift = 0
    while numerator:
        q, remainder = divmod(n, numerator)
        valuation = (numerator & -numerator).bit_length()-1
        if q.bit_length()+valuation > distance:
            break
        count += 1
        drift += 1-((q & -q).bit_length()-1)
        numerator = remainder
    return count, drift


def sample_rows(exponents, samples=10000):
    if samples < 2 or any(k < 4 for k in exponents):
        raise ValueError('expected at least two samples and exponents >= 4')
    for k in exponents:
        # floor(3 sqrt(k)/4), inside the proved second-moment range.
        distance = isqrt(9*k)//4
        seed = 20261028+k
        rng = Random(seed)
        count_sum = drift_sum = squared = cross = 0
        for _ in range(samples):
            count, drift = band_count_drift(k, rng.getrandbits(k)+1, distance)
            count_sum += count
            drift_sum += drift
            squared += drift*drift
            cross += count*drift
        variance = (squared-drift_sum*drift_sum/samples)/(samples-1)
        covariance = (cross-count_sum*drift_sum/samples)/(samples-1)
        yield dict(k=k, distance=distance, samples=samples, seed=seed,
                   count_sum=count_sum, drift_sum=drift_sum,
                   squared_drift_sum=squared, count_drift_sum=cross,
                   mean_drift=drift_sum/samples,
                   sample_variance_per_distance=variance/distance,
                   sample_covariance_per_distance=covariance/distance)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('distance', type=int, nargs='?', default=20)
    parser.add_argument('--sample', action='store_true')
    parser.add_argument('--samples', type=int, default=10000)
    args = parser.parse_args()
    writer = None
    if args.sample:
        rows = sample_rows((256, 1024, 4096, 16384), args.samples)
    else:
        alpha = log(2)/(1+log(2))
        rows = (dict(odd_only=odd, distance=d, mean_count=count,
                     mean_drift=mean, second_moment=second,
                     variance=second-mean*mean,
                     variance_minus_twice_mean_count=second-mean*mean-2*count,
                     variance_minus_twice_alpha_d=second-mean*mean-2*alpha*d)
                for odd in (False, True)
                for d, count, mean, second in clock_moments(args.distance, odd_only=odd)
                if d)
    for row in rows:
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
