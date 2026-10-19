"""Exact check of the fixed-denominator counting inequality (Lemma 7 of the paper):
   #{1 <= b < a : L(a,b) <= d} <= a*P(Q_d > X) + 2 S(X),   and the same for hitting depth h(a,b) <= d,
where L = Pierce length of b/a, P = Lebesgue measure on (0,1), Q_d = product of the first d Pierce digits,
S(X) = #{finite strictly increasing strings of positive integers (incl. empty) with product <= X}.
Lemma 7 counts 1 <= b <= a; this script omits b = a (L = 1), and scripts/check-math.py checks the
inclusive form. P(Q_d > X) is computed exactly as the total length of first-crossing intervals, using Shallit (1986):
cylinder of prefix (q_1..q_k) has length 1/(Q_k (q_k+1)); next digit j > q_k has conditional probability
(q_k+1)/(j(j+1)), so P(next digit > T | prefix) = (q_k+1)/(T+1) for integer T >= q_k.
Usage: python3 fixed_a_inequality_check.py"""
from fractions import Fraction as F

def strings_upto(X, maxlen):
    """yield (Q, last, k) for increasing strings with product <= X, length <= maxlen (incl. empty)."""
    stack = [(1, 0, 0)]
    while stack:
        Q, last, k = stack.pop()
        yield Q, last, k
        if k == maxlen: continue
        j = last + 1
        while Q * j <= X:
            stack.append((Q * j, j, k + 1)); j += 1

def S(X):
    return sum(1 for _ in strings_upto(X, 10**9))

def mu_cross(X, d):
    tot = F(0)
    for Q, last, _ in strings_upto(X, d - 1):
        T = X // Q                       # crossing: next digit > X/Q  <=>  next digit >= T+1
        if T <= last:                    # every next digit crosses
            tot += F(1, Q * (last + 1))
        else:
            tot += F(1, Q * (last + 1)) * F(last + 1, T + 1)
    return tot

def lengths(a, b):
    m, L, h, s = b, 0, None, 0
    while m > 0:
        if m == 1 and h is None: h = s
        L += 1; m = a % m; s += 1
    return L, h

def main():
    viol = 0; rows = []
    for a in (97, 360, 997, 1260, 2003, 2520):
        LH = [lengths(a, b) for b in range(1, a)]
        for d in (2, 3, 4, 5):
            cL = sum(1 for L, h in LH if L <= d)
            cH = sum(1 for L, h in LH if h is not None and h <= d)
            for X in (int(a ** 0.5), int(a ** 0.75), a):
                rhs = a * mu_cross(X, d) + 2 * S(X)
                ok = cL <= rhs and cH <= rhs
                viol += (not ok)
                rows.append((a, d, X, cL, cH, float(rhs)))
    for r in rows[::4]:
        print("a=%d d=%d X=%d  #L<=d=%d  #h<=d=%d  bound=%.1f" % r)
    print("violations:", viol, "of", len(rows))
    return int(viol != 0)

if __name__ == "__main__":
    raise SystemExit(main())
