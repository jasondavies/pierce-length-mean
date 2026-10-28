"""Aggregate entrance tails, retaining the original full-grid source weights.

The verified scope is finite. A uniform-in-exponent half-tail inequality
would imply a logarithmic mean upper bound; it is not proved here.
"""
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
import sys

from block_tail_report import read_histograms, tail

ROOT = Path(__file__).resolve().parents[1]


def global_rows(histograms):
    for k in sorted({k for k, _ in histograms}):
        local = [h for (h_k, _), h in histograms.items() if h_k == k]
        maximum = max(max(h) for h in local)
        counts = [sum(tail(h, t) for h in local) for t in range(1, maximum+2)]
        for t, (current, following) in enumerate(zip(counts, counts[1:]), 1):
            yield dict(original_exponent=k, at_least=t, entries_at_least=current,
                       entries_at_least_next=following,
                       half_tail_margin=current-2*following)


def generation_histogram(k, step):
    """Literal paths: count states after exactly step divisions, once per source."""
    if not 2 <= k <= 20 or not 0 <= step <= 20:
        raise ValueError('literal reproduction range: 2<=k<=20, 0<=step<=20')
    n = 1 << k
    counts = Counter()
    for b in range(1, n+1):
        m = b
        for _ in range(step):
            if not m:
                break
            m = n % m
        remaining = 0
        while m:
            q, r = divmod(n, m)
            if not r:
                break
            remaining += 1
            if not q % 2:
                break
            m = r
        if remaining:
            counts[remaining] += 1
    return dict(sorted(counts.items()))


def report(histograms):
    rows = list(global_rows(histograms))
    ratios = [(Fraction(row['entries_at_least_next'], row['entries_at_least']),
               row['original_exponent'], row['at_least']) for row in rows
              if row['at_least'] >= 2 and row['entries_at_least']]
    maximum, k, threshold = max(ratios)
    generations = [dict(original_exponent=19, step=t,
                        histogram=generation_histogram(19, t)) for t in (0, 1)]
    return dict(maximum_original_exponent=max(k for k, _ in histograms),
                global_half_tail_inequality_verified=all(
                    row['half_tail_margin'] >= 0 for row in rows if row['at_least'] >= 2),
                largest_successive_tail_ratio=dict(ratio=str(maximum),
                                                   original_exponent=k, at_least=threshold),
                fixed_generation_counterexamples=generations,
                scope='Finite exact checks only; uniform aggregate contraction is unproved.')


def main():
    with (ROOT/'data/block_tail_counts.csv').open() as stream:
        histograms = read_histograms(stream)
    if sys.argv[1:] == ['--counterexamples']:
        print(json.dumps(report(histograms), indent=2))
    elif sys.argv[1:]:
        raise SystemExit('usage: block_tail_global.py [--counterexamples]')
    else:
        rows = list(global_rows(histograms))
        writer = csv.DictWriter(sys.stdout, fieldnames=rows[0], lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


if __name__ == '__main__':
    main()
