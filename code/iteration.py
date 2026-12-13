"""Exact checks of simultaneous congruences and repeated grid reduction.

The short words exercise the algebraic hypotheses used in the proof.
No numerical example is used to choose a constant in the theorem.
"""
from collections import defaultdict
from fractions import Fraction
import json
from math import gcd, lcm, prod

from group_count import eligible, large_set, odd, prime_parts, walk_back
from reverse_coding import affine, prefix, word_from_endpoint


def crt(x, m, y, n):
    """Intersect two progressions, with no coprimality assumption."""
    g = gcd(m, n)
    if (x-y) % g:
        return None
    step = ((y-x)//g)*pow(m//g, -1, n//g) % (n//g)
    return x+m*step, lcm(m, n)


def constraint(true, alternative):
    """Congruence for the normalized original input x/n on the odd modulus."""
    p, c = affine(true)
    q, d = affine(alternative)
    g = gcd(p, odd(q))
    if (d-c) % g:
        return None
    modulus = odd(q)//g
    return ((d-c)//g*pow((-1)**len(true)*p//g, -1, modulus)) % modulus, modulus


def state(word, value, modulus):
    for digit in word:
        value = (1-digit*value) % modulus
    return value


def joint_example(z, true, first, second):
    """Two competing groups at the fourth and eighth true digits."""
    assert len(true) == 8 and len(first) == len(second) == 2
    assert all(eligible(word, z) for word in (true, first, second))
    assert true[3] != first[1] and true[7] != second[1]
    assert not (large_set(true[:3], z) & large_set(first[:1], z))
    assert not (large_set(true[:7], z) & large_set(second[:1], z))
    x, m = constraint(true[:4], first)
    y, n = constraint(true, second)
    h = gcd(m, n)
    t, modulus = crt(x, m, y, n)
    assert modulus*h == m*n
    # Make the actual starting numerator divisible by the powers of two
    # in the two competing products. The odd equation multiplies by 2^k.
    two = lcm(*(prod(w)//odd(prod(w)) for w in (first, second)))
    k = (100*prod(true)*modulus*two).bit_length()
    den = 1 << k
    start0, period = crt(den*t % modulus, modulus, 0, two)
    base, sign = affine(true)[1]*den, (-1)**len(true)*prod(true)
    step = abs(sign)*period
    endpoint = (base+sign*start0) % step or step
    start, rem = divmod(endpoint-base, sign)
    assert not rem and 0 < start <= den
    word, chain = prefix(den, start, 100)
    assert word == true and chain[-1] == endpoint
    recon = []
    for pos, other in ((4, first), (8, second)):
        pred = word_from_endpoint(den, other, chain[pos])
        assert pred and pred > chain[pos]
        for digit in other:
            quotient, pred = divmod(den, pred)
            assert quotient == digit
        assert pred == chain[pos]
        recon.append(word_from_endpoint(den, other, pred))
    details = {}
    for p in prime_parts(h, z)[1]:
        after_first = affine(first)[1] % p
        after_second = affine(second)[1] % p
        inputs = [after_first, state(true[4:5], after_first, p)]
        assert any(inputs)
        j = 4 if inputs[0] else 5
        allowed = [a for a in range(p)
                   if state(true[4:j]+(a,)+true[j+1:], after_first, p) == after_second]
        assert allowed == [true[j] % p]
        details[str(p)] = dict(digit_position=j+1, input_mod_prime=inputs[j-4], allowed=allowed)
    return dict(z=z, true=list(true), first=list(first), second=list(second),
                first_constraint=[x, m], second_constraint=[y, n], gcd=h,
                joint=[t, modulus], k=k, start=start, endpoints=[chain[4], chain[8]],
                alternative_inputs=recon, intervening=details)


def normalized_weights(n, endpoint, lo, hi, length):
    options = list(walk_back(n, endpoint, lo, hi, length))
    weights = {word: Fraction(odd(prod(word)), prod(word)) for word, _ in options}
    z = sum(weights.values())
    assert len(weights) == len(options) and z > 0
    return {word: weight/z for word, weight in weights.items()}


def stages(k, bounds):
    """All starts, classified by the first stage at which they terminate."""
    assert bounds[0] == 1
    original = 1 << k
    totals = [0]*len(bounds)
    fibres = defaultdict(list)
    max_paths = [0]*(len(bounds)-1)
    for start in range(1, original+1):
        den, x = original, start
        accumulated = 0
        digits = ()
        weights = Fraction(1)
        lengths = ()
        exponents = ()
        for i, (lo, hi) in enumerate(zip(bounds, bounds[1:])):
            assert x*lo <= den
            word, chain = prefix(den, x, hi)
            combined, literal = prefix(original, start, hi)
            digits += word
            assert combined == digits and literal[-1] == chain[-1] << accumulated
            if not chain[-1]:
                totals[i] += 1
                break
            opts = normalized_weights(den, chain[-1], lo, hi, len(word))
            weights *= opts[word]
            e = sum((a & -a).bit_length()-1 for a in word)
            lengths += (len(word),)
            exponents += (e,)
            assert chain[-1] % (1 << e) == 0
            den, x = den >> e, chain[-1] >> e
            accumulated += e
            assert den == original >> accumulated and x*hi <= den
            key = (i, x, lengths, exponents)
            fibres[key].append(weights)
            max_paths[i] = max(max_paths[i], len(fibres[key]))
        else:
            totals[-1] += 1
    assert sum(totals) == original
    assert all(sum(w, Fraction()) <= 1 for w in fibres.values())
    return dict(k=k, cutoffs=list(bounds), terminal_by_stage_and_survivors=totals,
                endpoint_length_exponent_classes=len(fibres), max_preimages_by_stage=max_paths)


def report():
    examples = [(3, (5, 7, 11, 19, 23, 26, 37, 41), (13, 17), (43, 47)),
                (5, (7, 11, 17, 23, 41, 52, 61, 67), (31, 39), (87, 89)),
                (3, (5, 7, 11, 19, 23, 26, 43, 47), (13, 17), (34, 37))]
    return dict(scope='Exact algebra and finite-stage checks. No asymptotic threshold is inferred.',
                pairs=[joint_example(*row) for row in examples],
                stages=[stages(10, (1, 4, 12, 32)), stages(13, (1, 5, 14, 30, 60))])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
