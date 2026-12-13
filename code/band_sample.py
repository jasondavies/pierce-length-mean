"""Sample the actual dyadic initial-band count in the proved Gaussian regime.

Numerators are uniform on 1..2**k. All trajectory arithmetic is integer-exact;
reported means, variances, and Gaussian CDF discrepancies are sampled evidence.
"""
import argparse
from collections import Counter
import csv
from math import erf, isqrt, log, sqrt
import random
import sys


def band_count(k, numerator, distance):
    if not (1 <= numerator <= 1 << k and 0 <= distance < k):
        raise ValueError('expected a grid numerator and 0 <= distance < k')
    n = 1 << k
    count = 0
    while numerator:
        q, remainder = divmod(n, numerator)
        initial_v = (numerator & -numerator).bit_length()-1
        if q.bit_length()+initial_v > distance:
            break
        count += 1
        numerator = remainder
    return count


def sample_rows(exponents, samples=20000, seed=20261030):
    if samples < 2 or any(k < 4 for k in exponents):
        raise ValueError('expected at least two samples and exponents >= 4')
    rng = random.Random(seed)
    alpha = log(2)/(1+log(2))
    sigma2 = log(2)*(1+2*log(2)**2)/(1+log(2))**3
    for k in exponents:
        # Exactly floor(1.5 sqrt(k)), with no rounding at integer boundaries.
        distance = isqrt(9*k)//2
        histogram = Counter(band_count(k, rng.getrandbits(k)+1, distance)
                            for _ in range(samples))
        total = sum(x*n for x, n in histogram.items())
        second = sum(x*x*n for x, n in histogram.items())
        mean = total/samples
        variance = (second-total*total/samples)/(samples-1)
        before = 0
        discrepancy = 0.0
        for x, n in sorted(histogram.items()):
            z = (x-alpha*distance)/sqrt(sigma2*distance)
            gaussian = (1+erf(z/sqrt(2)))/2
            discrepancy = max(discrepancy, abs(gaussian-before/samples),
                              abs(gaussian-(before+n)/samples))
            before += n
        yield dict(k=k, distance=distance, samples=samples, mean=mean,
                   mean_standard_error=sqrt(variance/samples),
                   mean_minus_alpha_d=mean-alpha*distance,
                   sample_variance_per_distance=variance/distance,
                   clt_variance_parameter=sigma2,
                   empirical_cdf_gap_to_gaussian=discrepancy)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', type=int, nargs='*', default=[256, 1024, 4096, 16384])
    parser.add_argument('--samples', type=int, default=20000)
    parser.add_argument('--seed', type=int, default=20261030)
    args = parser.parse_args()
    writer = None
    for row in sample_rows(args.exponents, args.samples, args.seed):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
