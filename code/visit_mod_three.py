"""Visit weights averaged conditionally on the root residue modulo three.

Floating-point data supplement the analytic proof; they do not establish it.
All averages are over residue classes, not over actual dyadic trajectories.
"""
from array import array
import argparse
import csv
from math import fsum, log
from pathlib import Path
import sys


def conditional_weights(limit, modulus=3):
    """Conditional visit averages for any positive odd modulus."""
    if limit < 1 or modulus < 1 or modulus % 2 == 0:
        raise ValueError('expected a positive limit and a positive odd modulus')
    degree = limit.bit_length()-1
    # [w^j] X_q(w)/q, where X_q is the conditional ancestor product.
    values = [[0.0]*modulus for _ in range(degree+1)]
    values[0] = [1.0]*modulus
    offsets = array('Q', [0])*(limit+1)
    cumulative = array('d')
    for q in range(1, limit+1):
        a = q-1
        if a:
            v = (a & -a).bit_length()-1
            for j in range(degree, -1, -1):
                old = values[j]
                source = values[j-v] if j >= v else [0.0]*modulus
                target = [0.0]*modulus
                for r in range(modulus):
                    target[(1-a*r) % modulus] += source[r]
                values[j] = [(a*old[r]+target[r])/q for r in range(modulus)]
        offsets[q] = len(cumulative)
        acc = [0.0]*modulus
        for v in range((limit//q).bit_length()):
            for r in range(modulus):
                acc[r] += q*(1 << v)*values[v][r]
                cumulative.append(acc[r])
    result = [array('d', [0.0])*(limit+1) for _ in range(modulus)]
    for q in range(1, limit+1):
        for r in range(modulus):
            result[r][q] = fsum(cumulative[offsets[q >> v]+modulus*v+((1 << v)*r) % modulus]
                                for v in range(q.bit_length()))
    return result


def rows(max_k):
    values = conditional_weights(1 << max_k)
    c = 2/(1+log(2))
    for k in range(1, max_k+1):
        q = 1 << k
        means = [values[r][q]/q for r in range(3)]
        average = fsum(means)/3
        yield dict(k=k, quotient=q, residue_zero_over_q=means[0],
                   residue_one_over_q=means[1], residue_two_over_q=means[2],
                   predicted_zero=3*c/4, predicted_nonzero=9*c/8,
                   average_over_q=average,
                   absolute_deviation_lower_bound_over_q=
                   fsum(abs(x-average) for x in means)/3,
                   predicted_lower_bound=c/6)


def correction_limit():
    """Proved limiting change in the full modulo-three baseline."""
    return (log(3)/2-1)/(4*(1+log(2)))


def baseline_correction(k, values, first_odd=3):
    """Signed conditional-minus-unconditional sum, optionally restricted."""
    if k < 1 or first_odd < 3 or first_odd % 2 == 0:
        raise ValueError('expected k >= 1 and an odd cutoff >= 3')
    n = 1 << k
    inverse = pow(n, -1, 3)
    return fsum(values[(mu*inverse) % 3][n//mu]
                -fsum(values[r][n//mu] for r in range(3))/3
                for mu in range(first_odd, n, 2))/n


def baseline_rows(max_k):
    values = conditional_weights(max(1, (1 << max_k)//3))
    root = Path(__file__).resolve().parents[1]
    with (root/'data/exact.csv').open() as stream:
        actual = {int(row['k']): int(row['total'])/int(row['n'])
                  for row in csv.DictReader(stream)}
    for k in range(1, max_k+1):
        n = 1 << k
        plain = 1+fsum(sum(values[r][n//mu] for r in range(3))/3
                       for mu in range(3, n, 2))/n
        correction = baseline_correction(k, values)
        conditioned = plain+correction
        yield dict(k=k, actual_mean=actual[k], unconditioned_baseline=plain,
                   conditioned_baseline=conditioned, correction=correction,
                   remaining_signed_discrepancy=actual[k]-conditioned,
                   proved_correction_limit=correction_limit(),
                   correction_minus_limit=correction-correction_limit())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_k', type=int, nargs='?', default=18)
    parser.add_argument('--baseline', action='store_true',
                        help='compare the conditioned and unconditioned grid baselines')
    args = parser.parse_args()
    if not 1 <= args.max_k <= 22:
        parser.error('implemented reproduction range is 1..22')
    writer = None
    for row in (baseline_rows(args.max_k) if args.baseline else rows(args.max_k)):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)


if __name__ == '__main__':
    main()
