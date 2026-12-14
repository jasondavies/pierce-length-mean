# Approaches to a linear upper bound

For [powers of two](README.md) write $Y_k=\ell_{2^k}(m)-1$ for the
number of nonterminal divisions. Several conditions would imply
$Q_k=O(k)$. Each remains open for unrestricted exponents.

| Sufficient condition | Consequence |
| --- | --- |
| [Bounded mean drift on odd starts](#valuation-drift) | $Q_k\le k+O(1)$ |
| [Comparison at every cap](#capped-means) | $\limsup Q_k/k\le\alpha$ |
| [Uniformly bounded visits per entry](#entries-into-a-level) | $Q_k=O(k)$ |
| [Nonpositive doubling correction](#doubling) | $Q_k\le k/2+2^{-k}$ |

## Valuation drift

The drift $Z$ sums $1-v_2(q)$ over nonterminal quotients $q$.
[Section 8](../drafts/research.pdf#page=49) gives two criteria.

- If $\mathbb E Z\le C$ on every odd grid, then
  $Q_k\le k-1+C+(2-C)2^{-k}$. The [exact means](../../data/valuation_drift_exact.csv)
  through exponent 27 have maximum $19/16$. Paired samples through
  exponent 4096 also give small values.
- If $\mathbb E Z^2\le C\mathbb E Y_k+C'$ on every full grid or every
  odd grid, then $Q_k\le k+O(\sqrt k)$. The same follows with $Z^2$
  replaced by $(\max(Z,0))^2$. [Enumeration](../../data/full_drift_square.csv)
  verifies the stronger inequality with $C=2$, $C'=0$ on both grids
  through $k=25$. The C calculation uses about 256 MiB.

### What is known for initial bands?

On the [initial bands](initial-bands.md) through $D=\lfloor c\sqrt k\rfloor$,
$0<c\le1.31982$, the mean drift on both grids converges exponentially
in $\sqrt k$ to $C_0$ between 0.812426711415 and 0.812426711416.
The proof uses $1-v_2(q)=s_2(q)-s_2(q-1)$, where $s_2$ counts binary ones.

In the continuous digit model the drift is a stopped martingale plus a
correction between zero and two. The variance asymptotic
$2\alpha D+2\kappa_V+C_2+o(1)$ transfers to either grid for $c\le1.05760$.
For $c<\sqrt{2/\log 2}$ the count and drift have a joint Gaussian limit
with covariance per band $2\alpha^2$. The continuous exponential tail
bound transfers with an exponentially small additive error.
[Exact cylinder calculations](../../code/test_clock_drift.py) check the
martingale identity. [Samples](../../data/clock_drift_sample.csv) through
exponent 16384 retain the paired moments. The uncontrolled part of the
drift comes after these initial bands.

### Why restricting the numerator can fail

On odd initial segments a congruence construction keeps mean nonterminal
length at most two while squared drift grows without bound. At denominator
4096 the 61 odd numerators up to 121 give a squared-drift total of 253
against $2\sum Y_k=242$.

Even the positive-part version with factor two fails at $k=66$ for
the 23 odd numerators up to 45, with totals 93 and 90. For fixed cap $M$
and $2^k>M$, the remainder chains and nonterminal drift are periodic in
$k$ with period dividing the lcm of $\operatorname{ord}_u(2)$ over odd
$u\le M$. [Complete periods](../../data/prefix_drift_period.json) give
a sharp factor $157/53$ for all $M\le45$ and all exponents. Factor three
fails at $M=47$, $k=46938$ with totals 178 and 171. The complete-grid
criteria remain open.

## Capped means

Let $X_D$ count visits in the first $D$ bands in the continuous model,
which keeps the actual valuation of each selected digit. The conjecture
is $\mathbb E\min(Y_k,t)\le\mathbb E\min(X_{k-1},t)$ for every $k,t\ge1$.
The separate independent-increment model reduces to a renewal process
with coefficient $\alpha$ [within that model](../drafts/research.pdf#page=205).

- **Range proved.** The first cap agrees exactly. For fixed $0<c<\log 2$,
  the comparison holds for all sufficiently large $k$ simultaneously up to
  $R=\lfloor\exp(c\log k/\log\log k)\rfloor$. A primitive-prime-divisor
  construction with primorials gives at least $k^{AR}$ odd length-two
  numerators eventually for each fixed $A>0$. A clock-tail estimate then
  gives the comparison.
- **Shifts.** For caps from 2 to $R$ one can reduce the clock horizon by
  any integer from 0 to $R$. Cap two obstructs a reverse comparison of
  all capped means with a fixed or polylogarithmic shift.
  [Integer certificates](../../data/shifted_cap_certificates.json) check
  sufficient conditions without full enumeration.
- **Remaining gap.** For $t=\lfloor\theta k\rfloor$ and fixed $\theta>0$,
  trajectories of length $o(\log k)$ contribute exponentially less than
  the continuous clock's capped deficit. The argument using short
  trajectories alone cannot reach these caps.
- **Finite evidence.** Grid histograms and numerical model probabilities
  support every cap through $k=25$. Stronger stochastic domination
  [fails at $k=7$](../../data/metric_clock_counterexample.json).
  Restricting to odd starts also breaks the second cap at $k=7$.

## Entries into a level

A block is a run of nonterminal visits at fixed remaining exponent
$K=k-v_2(m)$. A uniform bound on mean visits per entry under the actual
entry distribution implies $Q_k=O(k)$. [Section 32](../drafts/research.pdf#page=205)
studies the candidate bound of three.

| Estimate | Remaining levels $K$ | Scope |
| --- | --- | --- |
| [Mean at most $4430/2047$](../../data/level_blocks.csv) | 2–12 | Full grid, every original exponent |
| [Mean at most three](../drafts/sections/block-margin-certificates.tex) | 2–14 | Full and odd grids, every original exponent |
| [Visits per unit of charge](../drafts/sections/block-charge-certificates.tex) | 2–15, 16, 17–18 | Bounds of 3, 4 and 6 respectively on both grids, every original exponent |

The first calculation uses a finite ancestor recursion whose coefficients
stabilize by exponent 141. An independent count of 79,138,083 ancestors
confirms level 11. Level 12 has over three billion ancestors and direct
checks through original exponent 30. The [one-sided certificates](../../data/block_margin_certificates.json)
retain every potentially negative contribution to three times entries
minus visits. At level 14 the polynomial has degree 72 and uses ancestor
quotients only through 277.

For the last row, charge one to the first block and the valuation of the
incoming even quotient to each later block. The total is at most $k-1$.
If expected visits were at most $B$ times expected charge at each level,
then $Q_k\le1+B(k-1)$. The [charge certificates](../../data/block_charge_certificates.json)
leave the unweighted bound above level 14 open.

### Which stronger comparisons fail?

- **Conditioning on the incoming quotient.** [Conditional means are unbounded](../drafts/sections/entry-quotient-obstruction.tex)
  even when the original exponent is $K+1$ and the quotient has valuation
  one. A congruence lift isolates a predecessor of an arbitrarily long block.
  At original exponent 17, level 14 and quotient 200 the [histogram](../../data/entry_quotient_obstruction.json)
  has 10 blocks of length one and 58 of length four, giving mean $121/34>3$.
  Conditioning only on the valuation remains a separate question.
- **Monotonicity.** The full-grid mean decreases with the original
  exponent in all complete checks through level 12. Among odd starts at
  level 8 the mean increases from $266/193$ to $347/251$ between original
  exponents 12 and 13.
- **Comparison with the continuous law.** At initial level 27 the mean
  $149956490/67108863$ exceeds $1+\pi^2/8$. At level 28 the probability
  of length greater than one is $93032786/134217727$, exceeding $\log 2$
  by more than $10^{-6}$. An [exact divisor sum](../../code/block_first_tail.py)
  gives convergence of the first tail at rate $O(2^{-K/2})$.
- **Individual tails.** At level 27, raising the original exponent from
  27 to 28 increases the probability of length at least six. Successive
  tails fail to halve at $(k,K)=(23,17)$ and $(27,27)$.
  [Counts](../../data/block_tail_counts.csv) verify the bound of three
  and full-grid mean monotonicity for all 465 pairs $2\le K\le k\le31$.
  See the [certificates](../../data/block_tail_counterexamples.json) and
  [proofs](../drafts/sections/block-tails.tex).
- **Aggregate tails.** Halving after the first step when summed over
  levels would give $Q_k\le1+3(k-1)$. [Counts](../../data/block_tail_global.json)
  verify this through exponent 31. Halving separately at every division
  time fails at exponent 19, where the counts of remaining lengths 13
  and 14 at time zero are 20 and 12.
- **Divisibility.** In [Davies's moment framework](https://hexagonmath.org/pdf/2610.00588v1),
  if the first $2r-2$ remainders have valuation $v$, the positive Hankel
  invariant $I_r$ is divisible by $2^{v+r-1}$. A [binary construction](../drafts/sections/dyadic-hankel.tex)
  attains this valuation for every rank even with arbitrarily long
  following blocks of odd quotients. Independent determinants check
  [certificates](../../data/dyadic_hankel.json) through rank 10.

## Doubling

Write $H(n)=\sum_{m=1}^n\ell_{2n}(m)$ and $S(n)=nQ(n)$.
[Section 33](../drafts/research.pdf#page=269) gives

$$
Q(2n)-Q(n)=\frac12-\frac1{2n}+\frac{H(n)-S(n)}n.
$$

The conjecture $H(n)\le S(n)$ survives the [finite checks](../../data/doubling.txt).
A stronger version caps every length at the same integer. It passes
[exhaustive checks](../../data/capped_doubling.txt) for all $n\le100000$
and every cap. The first three caps are proved for powers of two using
length-two trajectories of Mersenne numerators. The fourth cap has a
divisor-count formula and [finite verification](../../data/short_counts.csv)
through $2^{63}$. The general case remains open.

The normalized gap at $n=103\cdot2^{17}$ is about $-0.01471$.
Among [55 further exact enumerations](../../data/selected_doubling.csv)
the closest is $n=941\cdot2^{14}$, with gap $-105267$ or about $-0.006828$
per numerator. Every cap passed. [Paired sampling](../../data/paired_doubling.csv)
through exponent 62 shows fluctuations in consecutive increments.

Several shortcuts [fail](../../data/counterexamples.json). At denominator
128, 14 odd inputs have length greater than four, whereas only 13 inputs
at denominator 64 have length greater than three. At $k=29$ the numerator
390601287 has length 31. For starts from 1 to 16 the total length is 32
at denominator 65536 and 31 at denominator 16. These examples leave the
mean and capped-mean doubling comparisons open.
