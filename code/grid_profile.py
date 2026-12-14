"""Exact band occupations and the exceptional set in research/drafts/sections/grid-profile.tex.

The finite examples use small caps and odd moduli. They illustrate the
identities and do not implement asymptotic choices of constants.
"""
from collections import Counter
from fractions import Fraction
import json
from math import fsum, log, prod

from dyadic import trajectory, v2
from residue_profile import limiting_profile
from windows import period_phase, subsets, valuation


def odd_band(k, d):
    if not 1 < d < k:
        raise ValueError("expected 1 < d < k")
    lower = 1 << (k-d)
    return range(lower+1, 2*lower, 2)


def exceptional(k, d, h):
    """Use only future transitions from the candidate, with no ancestors."""
    if h < 1:
        raise ValueError("cap must be positive")
    n, lower = 1 << k, 1 << (k-d)
    answer = set()
    for mu in odd_band(k, d):
        for v in range(d):
            m = mu << v
            for _ in range(h):
                m = n % m
                if m <= (lower << v) or v2(m) != v:
                    break
            else:
                answer.add(mu)
                break
    return answer


def band_counts(k, d, h, odd=False):
    band = odd_band(k, d)
    bad = exceptional(k, d, h)
    all_visits, capped = Counter(), Counter()
    hits = long_runs = 0
    starts = range(1, (1 << k)+1, 2 if odd else 1)
    for start in starts:
        visits = [(v2(m), mu) for m, _, _, mu, _ in trajectory(k, start)
                  if mu in band]
        assert len(set(v for v, _ in visits)) <= 1
        hits += any(mu in bad for _, mu in visits)
        long_runs += len(visits) > h
        all_visits.update(mu for _, mu in visits)
        capped.update(mu for _, mu in visits[-h:])
    return dict(bad=bad, all_visits=all_visits, capped=capped, hits=hits,
                long_runs=long_runs, population=len(starts))


def forward_restarted(k, d, j, v, cutoff, cap):
    """Count visits on a grid freshly started just below 2**(k-j)/cutoff."""
    band = odd_band(k, d)
    starts = range(1, (1 << (k-j))//cutoff, 2)
    counts = Counter()
    for x in starts:
        for i, (m, _, _, mu, _) in enumerate(trajectory(k, x << j)):
            if i > cap:
                break
            if mu in band and v2(m) == v:
                counts[mu] += 1
    return {mu: Fraction(counts[mu], len(starts)) for mu in band}


def class_restarted(k, d, j, v, cutoff, cap):
    """Evaluate the finite prefix formula with fixed restart valuation."""
    n_v = 1 << (k-v)
    answer = {}
    for mu in odd_band(k, d):
        r = n_v//mu
        value = Fraction()
        for word in subsets(cutoff, r):
            if len(word) > cap or valuation(word) != v-j:
                continue
            period, phase = period_phase(word)
            if (mu-n_v*phase) % period == 0:
                value += Fraction(cutoff*period, r*prod(word))
        answer[mu] = Fraction(2*r, n_v)*value
    return answer


def row(k, d, h, odd, modulus=315):
    band = odd_band(k, d)
    result = band_counts(k, d, h, odd)
    bad = result["bad"]
    full, capped = result["all_visits"], result["capped"]
    size = result["population"]
    profile = limiting_profile(modulus)
    constant = 2/(1+log(2))
    baseline = [float(profile[mu % modulus])*constant/mu for mu in band]
    return dict(k=k, d=d, cap=h, odd=odd, modulus=modulus, starts=size,
                odd_states=len(band), exceptional_states=len(bad),
                starts_hitting_exception=result["hits"], runs_over_cap=result["long_runs"],
                visits=sum(full.values()), visits_among_last_h=sum(capped.values()),
                visits_in_exception=sum(full[m] for m in bad),
                capped_visits_in_exception=sum(capped[m] for m in bad),
                total_baseline=fsum(baseline),
                capped_absolute_error=fsum(abs(capped[m]/size-b)
                                           for m, b in zip(band, baseline)),
                absolute_error_off_exception=fsum(abs(full[m]/size-b)
                                                  for m, b in zip(band, baseline)
                                                  if m not in bad))


def examples():
    return [row(k, d, h, odd) for k, d, h in (
        (12, 5, 1), (14, 7, 2), (16, 8, 3), (17, 10, 4))
            for odd in (False, True)]


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
