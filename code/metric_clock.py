"""The valuation clock of the continuous Pierce digit law.

This is the actual fixed-distance limiting law, using independent digit
indicators of probabilities 1/(q+1). It is not the separate i.i.d. renewal
approximation. The finite dyadic length need not be stochastically dominated
by this clock. All arithmetic in the counterexample is rational and exact.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json

from dyadic import trajectory, v2


def clock_law(distance, *, exact=False, cap=None):
    """Distribution of X_D; with cap, return the law of min(X_D, cap)."""
    if distance < 0 or (cap is not None and cap < 1):
        raise ValueError("expected nonnegative distance and positive cap")
    number = Fraction if exact else float
    zero = number(0)
    one = number(1)
    states = {(v, 0): one/(1 << (v+1)) for v in range(distance)}
    absorbed = defaultdict(lambda: zero)
    absorbed[0] = one/(1 << distance)
    for q in range(1, 1 << distance):
        next_states = defaultdict(lambda: zero)
        max_v = distance-q.bit_length()
        gain = v2(q)
        for (v, count), weight in states.items():
            if v > max_v:
                absorbed[count] += weight
                continue
            selected = weight/(q+1)
            next_states[v, count] += weight-selected
            next_count = count+1 if cap is None else min(count+1, cap)
            if v+gain > max_v:
                absorbed[next_count] += selected
            else:
                next_states[v+gain, next_count] += selected
        states = next_states
    for (_, count), weight in states.items():
        absorbed[count] += weight
    return [absorbed[count] for count in range(max(absorbed)+1)]


def stochastic_counterexample():
    """Exact witness against L(2^k,B)-1 <=st X_(k-1)."""
    k = 7
    n = 1 << k
    histogram = Counter(len(list(trajectory(k, b)))-1 for b in range(1, n+1))
    threshold = 5
    grid_cdf = Fraction(sum(count for length, count in histogram.items()
                            if length <= threshold), n)
    law = clock_law(k-1, exact=True)
    metric_cdf = sum(law[:threshold+1])
    difference = metric_cdf-grid_cdf
    assert difference > 0
    odd_grid_cap = Fraction(sum(min(len(list(trajectory(k, b)))-1, 2)
                                for b in range(1, n, 2)), n//2)
    previous = clock_law(k-2, exact=True)
    # Conditioning the geometric initial valuation to zero gives
    # Law(X_D | V=0) = 2 Law(X_D) - Law(X_(D-1)).
    odd_metric_cap = (2*sum(min(i, 2)*weight for i, weight in enumerate(law))
                      -sum(min(i, 2)*weight for i, weight in enumerate(previous)))
    assert odd_grid_cap > odd_metric_cap
    def pair(value):
        return {"numerator": value.numerator, "denominator": value.denominator}
    return {"k": k, "denominator": n, "distance": k-1,
            "nonterminal_threshold": threshold,
            "grid_nonterminal_histogram": dict(sorted(histogram.items())),
            "grid_cdf": pair(grid_cdf), "metric_cdf": pair(metric_cdf),
            "metric_minus_grid_cdf": pair(difference),
            "unique_length_seven_numerator": 93,
            "trajectory": [row[0] for row in trajectory(k, 93)],
            "odd_conditioning_counterexample": {
                "cap": 2, "grid_odd_capped_mean": pair(odd_grid_cap),
                "metric_given_V_zero_capped_mean": pair(odd_metric_cap),
                "grid_minus_metric": pair(odd_grid_cap-odd_metric_cap)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distance", type=int, nargs="?")
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--cap", type=int)
    parser.add_argument("--counterexample", action="store_true")
    args = parser.parse_args()
    if args.counterexample:
        print(json.dumps(stochastic_counterexample(), indent=2))
    elif args.distance is not None:
        print("count,probability")
        for count, probability in enumerate(clock_law(args.distance, exact=args.exact, cap=args.cap)):
            print(f"{count},{probability}")
    else:
        parser.error("supply distance or --counterexample")


if __name__ == "__main__":
    main()
