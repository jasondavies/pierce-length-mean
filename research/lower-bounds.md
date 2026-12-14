# Earlier lower bounds and short expansions

Use the [main paper](../paper/uniform-mean.pdf) for the uniform lower
bound and the explicit tail estimate. The inverse count below gives a
smaller exceptional set in a shorter range.

## Counting very short expansions

Put $L=\log N$, $S=\log L$ and $u=\log S$. The [inverse count](drafts/sections/ancestry.tex)
in [Section 14 of the extended draft](drafts/mean-lower-bound.pdf#page=50)
gives, for $j\ge1$,

$$
\#\{m\le N:\ell_N(m)\le j\}
\le 2^{jL/S-jLu/S^2+O(L/S+jL/S^2)}.
$$

In particular, for fixed $0<\varepsilon<1$, the fraction of lengths at most
$(S+(1-\varepsilon)u)/\log 2$ is at most $\exp(-(\varepsilon+o(1))Lu/S)$.
The proof recovers deleted prime factors from a congruence at the next
inverse step and sums over gcd histories with a weight. The
[checks](../code/ancestry.py) and [results](../data/ancestry.json) include
examples where either side of the divisor pair supplies the recovered factor.

## From reverse counts to overlapping intervals

The [October paper](october/pierce-length-mean.pdf) obtained the
square-root mean bound. The [reverse count](drafts/sections/reverse-coding.tex)
improves it for arbitrary denominators to

$$
Q(N)\ge\sqrt{2\log N}+c'\frac{\sqrt{\log N}}{\log\log N}
$$

for an absolute $c'>0$. The [dyadic argument](dyadic/) developed in stages.

| Method | Lower bound at $N=2^k$ | Idea |
| --- | --- | --- |
| [Adjacent congruences](drafts/sections/weighted-reverse.tex) and [two intervals](drafts/sections/group-count.tex) | $Q(2^k)\ge(2-o(1))\sqrt{k\log 2}$ | Count competing inputs over several reverse steps together. |
| [Iteration](drafts/sections/iteration.tex) | $\ell_{2^k}(m)\gg\sqrt{k\log k/\log\log k}$ for almost all starts | Bound the number of typical inputs that merge at a remainder, divide out accumulated powers of two and restart. |
| [Overlapping intervals](drafts/sections/windows.tex) | $\ell_{2^k}(m)\gg k/\log k$ for a positive fraction of odd starts | Compare the joint law of the reduced numerator and exponent with the law after resampling the numerator two intervals earlier. |
| [Extension to almost all starts](drafts/sections/typical-windows.tex) | The same order for almost all starts | Count two short histories at the endpoint of a longer one and take whole intervals in the reverse count. |

The [first checks](../code/windows.py) compare signed differences with
literal trajectories and check the second moment over complete periods.
The [extension checks](../code/typical_windows.py) cover the signed square
at a long endpoint and the normalization of reverse choices.

[Section 15 of the notebook](drafts/research.pdf#page=123) extends
the method to [arbitrary denominators](drafts/sections/universal.tex) using
[Fourier estimates](drafts/sections/all-primes.tex). See the
[checks](../code/test_universal.py) and [data](../data/universal.json).

## References

- [Erdős and Shallit (1991)](https://doi.org/10.5802/jtnb.41)
- [Ahn (2026)](https://arxiv.org/abs/2610.26594)
- [Shallit (1986)](https://www.mathstat.dal.ca/FQ/Scanned/24-1/shallit.pdf)
