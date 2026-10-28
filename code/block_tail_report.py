"""Summarize exact full-grid entry histograms; no sampling or extrapolation."""
from collections import defaultdict
import csv
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def read_histograms(stream):
    result = defaultdict(dict)
    for row in csv.DictReader(stream):
        k, level, j, count = (int(row[key]) for key in
                             ('original_exponent', 'level', 'block_length', 'inputs'))
        assert j not in result[k, level]
        result[k, level][j] = count
    return dict(result)


def tail(histogram, at_least):
    return sum(count for j, count in histogram.items() if j >= at_least)


def mean(histogram):
    return Fraction(sum(j*count for j, count in histogram.items()), sum(histogram.values()))


def witness(k, level, histogram):
    return dict(original_exponent=k, level=level, histogram=histogram,
                entries=sum(histogram.values()),
                visits=sum(j*n for j, n in histogram.items()),
                conditional_mean=str(mean(histogram)))


def metric_mean_bounds(terms=32):
    """Integral bounds for 1+sum_{j>=0}(2j+1)^(-2)."""
    if terms < 1:
        raise ValueError('expected at least one term')
    partial = 1+sum((Fraction(1, (2*j+1)**2) for j in range(terms)), Fraction())
    lower = partial+Fraction(1, 2*(2*terms+1))
    return lower, lower+Fraction(1, (2*terms+1)**2)


def report(histograms):
    maximum_k = max(k for k, _ in histograms)
    assert set(histograms) == {(k, level) for k in range(2, maximum_k+1)
                               for level in range(2, k+1)}
    halving, initial_halving, domination, increases = [], [], [], []
    maximum_mean = Fraction()
    lower, upper = metric_mean_bounds()
    metric_excess = []
    for (k, level), hist in sorted(histograms.items()):
        assert all(j >= 1 and n >= 0 for j, n in hist.items())
        maximum_mean = max(maximum_mean, mean(hist))
        if k > level and mean(hist) > mean(histograms[k-1, level]):
            increases.append((k, level))
        initial = histograms[level, level]
        if k == level and mean(hist) > upper:
            metric_excess.append(dict(row=witness(k, level, hist),
                                      metric_mean_lower=str(lower), metric_mean_upper=str(upper),
                                      separating_rational=str(Fraction(1117, 500)),
                                      excess_lower=str(mean(hist)-upper)))
        for j in range(2, max(hist)):
            a, b = tail(hist, j), tail(hist, j+1)
            if 2*b > a:
                item = dict(row=witness(k, level, hist), at_least=j,
                            tail_count=a, next_tail_count=b,
                            excess=2*b-a)
                halving.append(item)
                if k == level:
                    initial_halving.append(item)
        for j in range(2, max(hist)+1):
            now = Fraction(tail(hist, j), sum(hist.values()))
            before = Fraction(tail(initial, j), sum(initial.values()))
            if now > before:
                domination.append(dict(initial=witness(level, level, initial),
                                       later=witness(k, level, hist), at_least=j,
                                       initial_tail=str(before), later_tail=str(now),
                                       increase=str(now-before)))
    return dict(maximum_original_exponent=maximum_k, level_pairs=len(histograms),
                maximum_conditional_mean=str(maximum_mean),
                all_means_at_most_three=maximum_mean <= 3,
                full_grid_mean_increases=increases,
                first_metric_mean_failure=metric_excess[0] if metric_excess else None,
                first_tail_halving_failure=halving[0] if halving else None,
                first_initial_tail_halving_failure=initial_halving[0] if initial_halving else None,
                first_initial_domination_failure=domination[0] if domination else None,
                scope='Exact finite grids only; no uniform bound or monotonicity theorem.')


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/'data/block_tail_counts.csv'
    with path.open() as stream:
        print(json.dumps(report(read_histograms(stream)), indent=2))


if __name__ == '__main__':
    main()
