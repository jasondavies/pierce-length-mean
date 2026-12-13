"""Exact calculations for the digit record stopped by the band test."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import factorial, prod

from dyadic import v2
from initial_process import band_visits


def record_cutoff(D, v, word):
    exponent = D-v-sum(map(v2, word))
    return max(1 << max(0, exponent), 1+(word[-1] if word else 0))


def model(D, odd):
    """Generate just the feasible terminal words and use their atom masses."""
    def words(first, remaining, word):
        yield word
        for q in range(first, 1 << max(0, remaining)):
            yield from words(q+1, remaining-v2(q), word+(q,))

    masses = {}
    for v in range(1 if odd else D+1):
        p = Q(1) if odd else Q(1, 1 << min(v+1, D))
        for word in words(1, D-v, ()):
            masses[v, word] = p/(record_cutoff(D, v, word)*prod(word))
    assert sum(masses.values()) == 1
    return masses


def grid(k, D, odd):
    counts = Counter()
    n = 1 << k
    for b in range(1, n+1, 2 if odd else 1):
        w = tuple(q for _, q, _, _, _ in band_visits(k, b, D))
        counts[min(D, v2(b)), w] += 1
    return {key: Q(x, (n//2 if odd else n)) for key, x in counts.items()}


def cross(word, B):
    p = 1
    for i, q in enumerate(word):
        p *= q
        if p > B:
            return word[:i+1]
    return None


def certificate(p, z, u, c):
    """Rational upper bound on F and lower bound on the allowed constant."""
    z, u, c = map(Q, (z, u, c))
    # log(2) = 2 atanh(1/3).
    l0 = sum(Q(2, (2*j+1)*3**(2*j+1)) for j in range(15))
    l1 = l0+Q(9, 8)*Q(2, 31*3**31)

    def taylor(s):
        assert 0 <= s <= 5
        return sum(s**j/factorial(j) for j in range(41))

    phi_up = 1/(2-1/taylor(z*l0))
    a_up = (taylor(u)+2*u**41/factorial(41)-1)/u
    b = z+1-p-phi_up*a_up
    assert b > 0
    x = min(Q(1), z/(2*b))
    upper = z*x-b*x*x
    ceil_scaled = -((-upper*10**7)//1)
    bound = Q(ceil_scaled, 10**7)
    assert c*c*l1*bound < u
    return dict(p=p, z=str(z), u=str(u), upper_F=str(bound), valid_c=str(c))


def report():
    rows = []
    for D in (3, 4):
        for odd in (False, True):
            law = model(D, odd)
            for k in (6, 10, 14):
                actual = grid(k, D, odd)
                assert set(actual) <= set(law)
                delta = {a: abs(q-actual.get(a, 0)) for a, q in law.items()}
                assert max(delta.values()) <= Q(4, 1 << k)
                tv = sum(delta.values())/2
                low = sum(q for q in law.values() if q*(1 << k)*32 < 1)-Q(1, 32)
                high = sum(q for q in law.values() if q*(1 << k) < 32)+Q(1, 8)
                assert low <= tv <= high
                rows.append(dict(k=k, D=D, odd=odd, total_variation=str(tv),
                                 model_atoms=len(law), grid_atoms=len(actual),
                                 weighted_sum=str(sum((1+len(w))*x
                                                      for (_, w), x in delta.items()))))
    return dict(constants=[certificate(1, '3.112', '1.769', '1.31982'),
                           certificate(2, '5.966', '2.288', '1.05760')],
                examples=rows)


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
