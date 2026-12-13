# Pierce lengths for general denominators and powers of two

## Universal lower bound

For a fixed positive integer `N`, start from uniform `1 <= m <= N`
and count divisions in `m <- N mod m` through the division producing
zero. Write `Q(N)` for the mean. The [main paper](paper/uniform-mean.pdf)
([single LaTeX source](paper/uniform-mean.tex)) gives the following
bound for every sufficiently large integer `N` with an absolute
constant `c > 0`.

    Q(N) >= c log(N) / log log(N).

More precisely, for 1 <= j <= b log(N) / log log(N) the fraction
of starts of length at most j is O(exp(-c' log(N)/j)) for absolute
positive constants b and c'. This gives the same mean bound over
coprime numerators. Theorem 1.2 compares the **joint record** of
counts of digits in geometric intervals and the gcd of their total
product with `N` to the independent selection law. This reaches
`log X <= b_0 log N / log log N` with an absolute choice of the
ratio of successive interval endpoints. The proof compares two
consecutive intervals at a time. It retains the last numerator, so the
next comparison can start with the same deterministic continuation.

See the [publication notes](PUBLICATION.md) for the proof outline,
literature, reproducible source archive and scope of verification.
[Lean](verification/README.md) checks finite arithmetic statements.
[Exact grid tests](code/test_uniform_mean.py),
[phase tests](code/test_uniform_phases.py) and
[initial digit tests](code/test_uniform_initial.py) complement the paper.
The analytic proof has yet to receive independent review.

The [longer research draft](paper/mean-lower-bound.pdf)
([LaTeX](paper/mean-lower-bound.tex)) treats additional questions on
highly divisible denominators. The [notebook](paper/research.pdf)
contains an [earlier argument for arbitrary denominators](paper/universal.tex)
using the [Fourier estimates](paper/all-primes.tex), with
[checks](code/test_universal.py) and [data](data/universal.json).
A matching upper bound on a sequence of highly divisible denominators
and logarithmic order for primes remain open here.

The [inverse count](paper/ancestry.tex) gives a separate estimate
for very short expansions. For L = log N, S = log L, u = log S,
there are at most

    2^(j L/S - j L u/S² + O(L/S + j L/S²))

starts of length at most j. In particular, for fixed 0 < eps < 1,
at length (S + (1-eps) u)/log 2 the exceptional fraction is at
most exp(-(eps+o(1)) L u/S). The proof recovers deleted prime
factors from a congruence at the next inverse step and sums over
gcd histories with a weight. The [checks](code/ancestry.py) and
[results](data/ancestry.json) include examples where the recovered
factor is taken from either side of the divisor pair.

## Average over denominators

Let P(n) be the maximum length over all starting numerators at n.
The [upper bound paper](paper/average-length.pdf)
([text](paper/average.tex), [wrapper](paper/average-length.tex))
gives two estimates for the average of P(n) over n up to X.

- An elementary argument gives O(X^(1/6)). It counts pairs of small
  drops by congruences and longer runs by spacing of reduced fractions.
- For every eps > 0, the bound improves to O_eps(X^(1/7+eps)). The
  argument uses Poisson summation for three drops. The same estimate
  controls short vectors when counting a fourth drop.

The latter exponent also holds on average over primes, and over any
set of X^(1-o(1)) integers up to X, including the multiples of an
integer E = X^o(1). These estimates apply to Q(n) as well. They leave
the logarithmic bound for primes and the matching upper bound for
individual highly divisible denominators open.
See the [exact checks](code/test_average.py) and [results](data/average.json).

The [short interval and prescribed factor estimates](paper/sparse.tex)
give further bounds on the average of P(n) in [X,2X).

- On every interval of length X^k for 0 < k <= 1, the bound is
  X^(1/4-d) exp(O((log log X)^2)), where
  d = min(1/36, ((sqrt(1+8k)-1)/4)^2). This also saves on the
  quarter power when log of the interval length grows faster than
  sqrt(log X) log log X, including intervals of length exp(y)
  starting at n_y.
- For fixed 0 < eta <= 1/10, on the multiples of any E <= X^(3/4-eta)
  the bound is O_eta(X^(1/4-10^(-15) eta^6)). This includes large
  prescribed factors E = n_y. The argument uses Heath-Brown's
  [derivative estimate](https://arxiv.org/abs/1601.04493).

The [finite checks](code/test_sparse_grids.py) and
[data](data/sparse_grids.json) cover both types of shared remainders,
the congruence lattice and the passage to primitive pairs.

## The sublogarithmic upper bound question

The intermediate upper-bound target **Q(n_y) = o(log n_y)** is open here.
It would already refute the proposed uniform logarithmic lower
bound. The [full trajectory estimates](paper/descent.tex) give two
results toward it. Write L = log n_y, S = log L and u = log S.

- The expected log of the last digit and the expected log of the
  full length are O(L/u). For K/u <= b < 1, the probability that
  the log of the full length exceeds bL/4 + C S² is at most

      O(exp(-c min(sqrt(L u), b S u/(1-b)))).

  These bounds include coprime starts. Even the improved tail bound
  allows exceptional starts to dominate the arithmetic mean.
- On the full grid let w(x) be the fraction of starts visiting x and
  z(x) = x/gcd(x,n_y). For 0 < eta <= log 2, give x the integer
  level floor(log(z(x)/w(x))/eta). Edges within one level form
  disjoint paths. On each such path the gcd stays fixed, and both
  the remainder and w vary by a factor below exp(eta). The expected
  number of levels visited is O(L/(eta u)). Taking eta = u^(-1/4),
  the expected length after counting up to floor(sqrt(u)) visits
  per level is O(L/u^(1/4)). The full target is equivalent to a
  bound o(L) for the sum, over longer components, of component
  size times the visit probability at its largest remainder.

The [exact checks](code/test_descent.py) compare visit sets with
counts from the inverse trees. [Data](data/descent.json) include
all starts at n_7 and at each of 720719, 720720 and 720721.

## Highly divisible denominators

For `n_y` having exponent `round(y/(p-1))` at each prime `p <= y`,
the [comparison with blocks chosen by count](paper/tuned.tex) gives

    Q(n_y) >= (1 - o(1)) y,   log(n_y) ~ y log y.

The comparison holds up to `log X = y (1 - K_B / log log log(n_y))`.
The [factorization formula](paper/factorization.tex) estimates the
expected log gcd through that cutoff by a sum of truncated Poisson
means. The independent arithmetic model from the predecessor project
has expected stopping time `y - (1 - C_* + o(1)) y / log y`, where
`0.765541 < C_* < 0.765611` by [integer bounds](code/tuned.py).
This expansion for the model does not give the missing upper bound
for grid trajectories.

[Direct samples](data/tuned_samples.json) use fresh starts and include
`y = 2000` and `y = 4000`. The corresponding normalized sample means
`mean * log log(n_y) / log(n_y)` are 1.2852 and 1.2777. The table in
the paper gives sample sizes and standard errors. All trajectories
use integer division. The optional `--fast` switch on
[the sampler](code/tuned_samples.py) uses python-flint.

The [full trajectory bounds](paper/gains.tex) split the count into
`D_1` steps that change the reduced denominator and `Z` steps that
leave it unchanged. For `N=n_y`, the expectation of `D_1` is of order
`y`, and for a modified family with extra copies of the larger primes
it equals `y + O(y / log log y)`. Only the bound `E Z = O(y)` remains
for a matching upper bound on either family. On the original grids
before the last comparison cutoff, `Z` is asymptotic in probability
to `exp(-EulerGamma) y / log y` and its longest consecutive run is
asymptotic in probability to `log y / log log y`. The comparison
does not give an upper bound for the uncapped mean of `Z`.
[Data](data/gain_counts.json) include every start through `y=7` and
sample counts through `y=4000`. The [collector](code/gain_counts.py)
accepts `--fast` for the optional python-flint arithmetic.

The [grouped history theorem](paper/records.tex) retains much of
the arithmetic information beyond the total gcd. Use the convention
of dividing out only the factors removed by digits. Keep the remaining
numerator and products of removed factors in consecutive groups of k
selected digits after the initial cutoff. If t = log X is comparable to y
and (1-t/y) log log log N tends to infinity, the number W of starting
numerators giving the same record as a uniform start satisfies

    log W / (t log log log N) -> max(log k - 1, 0) in probability.

In particular a fresh grid near the final cutoff succeeds in total
variation with groups of three, and fails with groups of two, for the
joint record including the remaining numerator. The result extends to
different group sizes at different primes. The [checks](code/test_records.py)
include the resampling law computed by [exact enumeration](data/records.json).
The theorem leaves the uncapped contribution of the later steps open.

The [uncapped estimates](paper/uncapped.tex) give, on the original
family and for some absolute positive c, the mean number of digits
below X as the harmonic number H_X minus one with error O(X^(-2))
through

    log X <= c sqrt(log(N) log log log(N)).

For growing log X at least (log log N)^62 in this range, the mean
number of steps leaving the reduced denominator unchanged before X
is asymptotic to exp(-EulerGamma) log(X) / log(y). These results
include all starts with their actual counts. They cover a smaller
range than the earlier capped comparison. The [checks](code/uncapped.py)
cover the new reverse count and the adaptive choice of intervals,
with [exact results](data/uncapped.json).

For the **complete mean**, put L = log N, u = log log L and
W = sqrt(L u). The [product cutoff argument](paper/remaining.tex)
combines the remaining denominator with the
[quarter-power estimate of Davies](https://github.com/jasondavies/pierce-quarter-power)
to obtain, for N = n_y,

    log Q(N) <= L/4 - 2 W + (1 - EulerGamma + log zeta(5/4) + o(1)) W/u.

This is still far above the conjectured order y. The two correction
terms are sharp for the negative moment of the removed factor at
this cutoff. In particular, the log probability of removing no factor
is -2 W + (1 - EulerGamma + o(1)) W/u. Getting a substantially
smaller bound requires control of what happens after this cutoff.
[Exact checks](code/remaining.py) compare the stopped partition with
integer trajectories on [small grids](data/remaining.json).

A [second product cutoff](paper/spacing.tex) improves this to

    log Q(N) <= L/4 - sqrt(6) W
                + sqrt(3/2) (1 - EulerGamma + log zeta(5/4) + o(1)) W/u.

For *every* denominator, a spacing argument compares an initial
prefix with product crossing about sqrt(N) and a continuation with
product crossing about N. It retains the count, crossing digit and
gcd of the prefix and the entire continuation word up to its cut.
The [code](code/spacing.py) gives [exact comparisons](data/spacing.json)
on small grids, including products beyond N.

For each fixed grid, a [correlation estimate](paper/reciprocals.tex)
extends the first product to N^(10/19-o(1)). It uses the Weil bound
for Kloosterman sums and a bound on the number of words with equal
affine phases modulo a divisor. A [second argument](paper/dual.tex)
reaches N^(28/53-o(1)) using two steps of differencing in the
Fourier variable and [Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18).
Writing a = 81/53, this yields on the original family

    log Q(N) <= L/4 - 2 sqrt(a) W
                + sqrt(a) (1 - EulerGamma + log zeta(5/4) + o(1)) W/u.

The [code](code/reciprocals.py) checks the determinant calculation
and the reciprocal phases with rational arithmetic, with
[results](data/reciprocals.json) on small grids. The [additional
checks](code/test_dual.py) compare exact Kloosterman phase counts,
the shift multiplicities and the exponents in the second argument.
See the [data](data/dual.json).

When [averaging over multiples](paper/multiples.tex), counting close
pairs of frequencies by inverting both words at an auxiliary integer
denominator allows the first product to be much larger. On a set
with counting function x^(1-o(1)), for the full and coprime means,

    log Q(N) <= L/4 - sqrt(8) W
                + sqrt(2) (1 - EulerGamma + log zeta(5/4) + o(1)) W/u.

These denominators allow a large variable cofactor. This estimate
does not assert the stronger saving on n_y. See the [finite
checks](code/multiples.py) and [results](data/multiples.json).

## Powers of two

Research started October 27, 2026. The full dyadic asymptotic is **unsolved**.

For `N = 2^k`, iterate `m <- N mod m` from a uniformly chosen integer
`1 <= b <= N`, counting the final division. Write `Q_k` for the mean length.
The target is to prove or refute

    Q_k ~ k log(2)/(1 + log(2)).

The first milestone is `Q_k = Theta(k)`. Numerical agreement is not a proof.
No independence assumption on successive remainders is accepted as a theorem.

**December 12, 2026.** The [research notebook](paper/research.pdf)
now gives, for an absolute constant `c > 0` and every sufficiently large `k`,

    Q(2^k) >= c k / log k.

The [overlapping intervals argument](paper/windows.tex) gives this order
on a fixed positive fraction of the odd starts. It compares the actual
distribution of the reduced numerator and accumulated exponent with
the distribution after resampling the numerator two intervals earlier.
The comparisons use exact arithmetic on residue classes and have summable
errors. The [finite checks](code/windows.py) compare the signed difference
against literal trajectories and check the corresponding second moment
by summing complete periods.

The [extension to almost all starts](paper/typical-windows.tex) gives
`length >= c k / log k` outside a vanishing fraction of numerators. It
controls the loss in the initial part of the path by counting two short
histories at the endpoint of a longer one. Small densities are handled
by taking whole intervals in the reverse count. The
[exact checks](code/typical_windows.py) include the signed square at a
long endpoint and the normalization of these reverse choices.

In the [initial bands](paper/initial-process.tex) there is also a rate
theorem. Stop when the odd part of the numerator first falls below
`2^(k-D)`. For every growing `D <= c' k / log k` with a sufficiently
small absolute `c'`, the count divided by `D` tends in probability
to `alpha = log(2)/(1+log(2))`, on both the full and odd grids.
The sum of quotient valuations divided by `D` has this limit in
mean absolute error. The same type of mean convergence holds for
the count per band with fixed quotient valuation `v` and log decrease
at least `s >= 0`, with limit `alpha 2^(-v-1) exp(-s)`, if `v+s > 0`.
The proof also gives a Gaussian limit after logarithmic averaging
over growing distance ranges. Even here the uncapped count needs
a bound on odd quotients with arbitrarily small log decrease.

The [quantitative estimates](paper/quantitative.tex) give an
exceptional probability at most `exp(-c t)` for count and valuation
deviations larger than `C sqrt(D t)`, uniformly through band `D`,
when `t0 <= t <= min(D, L^0.22)`, `D (t + log(2+D)) <= a L`, and
`L = k log(2)`. The constants are absolute. For each fixed `A > 1`
the mean count capped at `D^A` is asymptotic to `alpha D` at
`D = floor(c_A k/log k)` for sufficiently small `c_A > 0`.
The [checks](code/quantitative.py) compute joint moments both by
propagating masses modulo a common period and by solving the
simultaneous congruences on the original input.

The [joint distribution result](paper/full-reset.tex) compares the
actual count and valuation gain at any fixed number of prescribed
distances with the independent digit model, in total variation.
For each fixed power of saving the largest distance can be a
sufficiently small constant times `k/log k`. In particular the
Gaussian limit now holds at one prescribed growing distance.
The uncapped gain has mean `alpha D + kappa_V - C_0 + O(D^(-2))`
and variance `(sigma^2 + 2 alpha - 4 alpha^2) D + o(D)`.
The proof uses [Fourier averaging at small primes](paper/spectral.tex)
and bounds how well the final state can reveal an earlier large
prime. [Exact finite examples](data/full_reset.json) include joint
comparisons against complete grids and conditional second moments.

The [estimate at all odd primes](paper/all-primes.tex) and
[transfer to the grid](paper/exponential-law.tex) give an error
`O(exp(-c H))` with `H = min(D, L/D)` and `D log(2+D) <= a L`.
The comparison also keeps a list of counts and valuation gains in
successive blocks of fixed binary width. In a coupling with the
independent model the maximum difference of the paths through
distance `D` is `O(log(2+D))` with high probability. The centered
count and drift paths, scaled by `sqrt(D)` and interpolated at
times `d/D`, converge jointly to Brownian motion with the covariance
in the notebook. For `D <= M <= D exp(c' H)` the mean count capped at
`M` is `alpha D + kappa_V + O(exp(-c'' H))` for small positive
constants. The valuation gain needs no cap. The gap to the full
mean remains, even within this initial range, because the error
can be larger than the reciprocal of the maximum count.
[Finite checks](code/test_all_primes.py) test the Fourier identities
on units of odd composite moduli and compare exact [block records](data/all_primes.json)
on small grids with the independent law.

The [full residue weights](paper/residue-l1.tex) satisfy
`Omega_q / q -> 2 H / (1+log 2)` in `L^(1+eta)` for some fixed
`eta > 0` on the space of uniform odd-prime residues. The error
is bounded by a negative power of `log q`. The proof cuts off
paths with too many prime divisors of an intermediate residue
minus one, and uses the spread of the valuations to control the
remaining second moment. The original second moments diverge.
The [finite checks](code/test_residue_l1.py) compare shifted
kernels and complete periods. The dyadic mean samples special
residues and needs an additional estimate.

The [individual visit theorem](paper/grid-profile.tex) reaches the
actual dyadic grids in a band at growing distance `d <= a k/log k`.
For a uniformly chosen odd numerator `mu` in the band, the product
of `mu` and its visit probability converges in distribution to
`2 H / (1+log 2)`. With `h` a small multiple of `min(d,k/d)`,
keeping only the last `h` visits gives a summable absolute error
against the explicit orbit profile, bounded by a negative power of
`d`. The full band mean equals `alpha` plus the expected occupation
of an explicit exceptional set, up to the same error. At most an
`exp(-c h log h)` fraction of odd states belong to the set, and a
trajectory hits it with probability at most `exp(-c h)`. The number
of visits given a hit is the unresolved part. [Exact checks](code/test_grid_profile.py)
compare the counting identities with literal trajectories on both
grids and with the recursive ancestor counts.

The [merger theorem](paper/merger-extremes.tex) studies the positive
remainder reached after processing digits below a fixed cutoff
`R = 2^d`, in the same range of `d`. For a random start on either
grid, let `p(m)` be the probability of its endpoint and write
`j = v_2(m)`, `T = log R`. The logarithm of `2^k p(m)/(2 R 2^j)`
has leading term `(2 log 2 - 3/2) log T` in probability and a
Gumbel limit with the finer centering and scaling in the theorem.
The proof uses the largest adjusted count of primes dividing
one minus a recent normalized remainder. [Finite checks](code/test_merger_extremes.py)
verify the endpoint and inclusion formulas. The [data](data/merger_extremes.json)
separate exact small grids from an independent Poisson model, which
converges very slowly even with deterministic penalties. This
distributional statement leaves rare large multiplicities uncontrolled.

The [stopped digit record](paper/stopped-record.tex) gives exponential
accuracy for the uncapped mean through 1.31982 times the square root
of k, and for the drift variance through 1.05760 times the square root
of k. The proof discounts the possible number of remaining visits by
the valuation already gained when a product first passes its cutoff.
For the complete list of digits passing the band test the total
variation distance has a Gaussian transition at about 2.87605 times
the square root of k. [Exact examples](data/stopped_record.json) and
[rational certificates](code/stopped_record.py) check the finite
identities and the numerical constants.

The [terminal bounds](paper/terminal-window.tex) place the exponent
of the final quotient between `w` and `k-w` on the odd grid with
exceptional probability `O_B(k^(-B))`, where `w = b_B k/log(2+k)`.
Summed over all original exponents, the probabilities of finishing
at a quotient at most `2^h` total between `h + c h/log h` and
`C h log h` for large `h`. The previous upper bound was quadratic.

The [integer-threshold data](data/initial_process.json) separate exact
small grids from seeded samples. For example, 500 samples at `k = 4096`
through `D = 3072` gave 0.40963 visits and 0.40869 valuation gain
per band. This distance is far outside the proved range.

The [iteration argument](paper/iteration.tex) gives a lower bound of order
`sqrt(k log k / log log k)` for all but a vanishing proportion of starts.
It controls the number of typical inputs that can merge at a remainder,
then divides out the accumulated powers of two and restarts.
**Both linear bounds and the conjectured asymptotic remain open here.**
These are research arguments without independent review.

The [two-stage bound](paper/group-count.tex) first gives the explicit
lower estimate `(2 - o(1)) sqrt(k log 2)`. A [one-step calculation](paper/weighted-reverse.tex)
uses adjacent congruences to count competing inputs. For all sufficiently
large integer denominators the [elementary argument](paper/reverse-coding.tex)
gives, for an absolute `c' > 0`,

    Q(N) >= sqrt(2 log N) + c' sqrt(log N) / log log N.

The predecessor project is `../pierce-length-mean`, whose general square-root
lower bound and arithmetic identity motivate this investigation. This repository
studies the full dyadic trajectories rather than only their short prefixes.

## Reproduction

For the main paper alone, see the [short build instructions](PUBLICATION.md#reproduction).

Python 3 and a C compiler are sufficient for the experiments. See the scripts in
`code/`. Exact enumeration and sampled estimates are reported separately.
The optional sparse short-length counter additionally uses SymPy.

```sh
mkdir -p build
python3 code/reverse_coding.py > data/reverse_coding.json
python3 code/weighted_reverse.py > data/weighted_reverse.json
python3 code/group_count.py > data/group_count.json
python3 code/iteration.py > data/iteration.json
python3 code/windows.py > data/windows.json
python3 code/typical_windows.py > data/typical_windows.json
python3 code/initial_process.py > data/initial_process.json
python3 code/quantitative.py > data/quantitative.json
python3 code/full_reset.py > data/full_reset.json
python3 code/all_primes.py > data/all_primes.json
python3 code/stopped_record.py > data/stopped_record.json
python3 code/residue_l1.py > data/residue_l1.json
python3 code/grid_profile.py > data/grid_profile.json
python3 code/merger_extremes.py > data/merger_extremes.json
python3 code/universal.py > data/universal.json
python3 code/uniform_mean.py > data/uniform_mean.json
python3 code/tuned.py > data/tuned.json
python3 code/tuned_samples.py > data/tuned_samples.json
python3 code/gain_counts.py > data/gain_counts.json
python3 code/uncapped.py > data/uncapped.json
python3 code/remaining.py > data/remaining.json
python3 code/spacing.py > data/spacing.json
python3 code/multiples.py > data/multiples.json
python3 code/ancestry.py > data/ancestry.json
python3 code/reciprocals.py > data/reciprocals.json
python3 code/dual.py > data/dual.json
python3 code/average.py > data/average.json
python3 code/sparse_grids.py > data/sparse_grids.json
python3 code/descent.py > data/descent.json
python3 code/records.py > data/records.json
cc -O3 -Wall -Wextra -Werror code/exact.c -o build/exact
build/exact 31 > data/exact.csv # optional: 8 GiB memory
python3 code/dyadic.py 64 256 1024 4096 --samples 2000 > data/sampled.csv
python3 code/certificates.py > data/counterexamples.json
cc -O3 -Wall -Wextra -Werror code/doubling.c -o build/doubling
build/doubling all 50000 > data/doubling.txt
build/doubling random 10000000 1000 20261027 >> data/doubling.txt
cc -O3 -Wall -Wextra -Werror code/structured_doubling.c -o build/structured_doubling
build/structured_doubling > data/structured_doubling.txt
cc -O3 -Wall -Wextra -Werror code/selected_doubling.c -o build/selected_doubling
build/selected_doubling 15417344
cc -O3 -Wall -Wextra -Werror code/capped_doubling.c -o build/capped_doubling
build/capped_doubling 100000 > data/capped_doubling.txt
cc -O3 -Wall -Wextra -Werror code/paired_doubling.c -lm -o build/paired_doubling
build/paired_doubling > data/paired_doubling.csv
cc -O3 -Wall -Wextra -Werror code/occupation.c -o build/occupation
build/occupation 27 > data/occupation.csv
python3 code/occupation_limit.py 20 > data/occupation_limit.csv
python3 code/occupation_limit.py 5 --exact > data/occupation_limit_exact.csv
python3 code/occupation_mod_three.py 18 > data/occupation_mod_three_limit.csv
build/occupation 27 --mod-three > data/occupation_mod_three.csv
python3 code/metric_clock.py --counterexample > data/metric_clock_counterexample.json
python3 code/clock_moments.py 20 > data/clock_moments.csv
python3 code/clock_drift.py > data/clock_drift_moments.csv
python3 code/clock_drift.py --sample > data/clock_drift_sample.csv
cc -O3 -Wall -Wextra -Werror code/full_drift_square.c -o build/full_drift_square
build/full_drift_square > data/full_drift_square.csv
python3 code/prefix_drift_period.py > data/prefix_drift_period.json
python3 code/dyadic_hankel.py > data/dyadic_hankel.json
python3 code/band_sample.py > data/band_sample.csv
python3 code/level_blocks.py 12 > data/level_blocks.csv
python3 code/level_blocks.py --counterexamples > data/level_block_counterexamples.json
cc -O3 -Wall -Wextra -Werror code/block_tail_counts.c -o build/block_tail_counts
build/block_tail_counts --max 31 > data/block_tail_counts.csv # optional: 10 GiB memory
python3 code/block_tail_report.py > data/block_tail_counterexamples.json
python3 code/block_tail_global.py > data/block_tail_global.csv
python3 code/block_tail_global.py --counterexamples > data/block_tail_global.json
python3 code/block_margin_certificate.py > data/block_margin_certificates.json
python3 code/entry_quotient_obstruction.py > data/entry_quotient_obstruction.json
python3 code/block_charge_certificate.py > data/block_charge_certificates.json
build/block_tail_counts --direct 28 27 # independent literal trajectories; constant memory
python3 code/ancestor_averages.py 6 > data/ancestor_averages.csv
python3 code/ancestor_averages.py --counterexample > data/ancestor_counterexample.json
python3 code/entry_ratio_obstruction.py > data/entry_ratio_obstruction.json
python3 code/terminal_mass.py 9 > data/terminal_mass.csv
cc -O3 -Wall -Wextra -Werror code/terminal_distribution.c -o build/terminal_distribution
build/terminal_distribution 27 > data/terminal_distribution.csv
python3 code/valuation_drift.py --exact > data/valuation_drift_exact.csv
python3 code/valuation_drift.py --constant > data/valuation_drift_constant.json
python3 code/valuation_drift.py > data/valuation_drift_sample.csv
python3 code/stopped_drift.py > data/stopped_drift_sample.csv
python3 code/stopped_drift.py --counterexample > data/shifted_grid_counterexample.json
python3 code/block_first_tail.py > data/block_metric_counterexample.json
python3 code/shifted_caps.py > data/shifted_cap_certificates.json
python3 code/odd_visit_weights.py > data/odd_visit_witnesses.json
python3 code/harmonic_obstruction.py > data/harmonic_obstruction.json
python3 code/prime_amplification.py > data/prime_amplification.json
python3 code/visit_average.py 20 > data/visit_average.csv
python3 code/visit_mod_three.py 18 > data/visit_mod_three.csv
python3 code/visit_mod_three.py 18 --baseline > data/visit_mod_three_baseline.csv
python3 code/residue_profile.py > data/residue_profile.csv
python3 code/residue_profile.py --moments > data/residue_moments.csv
python3 code/visit_moments.py > data/visit_moments_sample.csv
python3 code/visit_spectral.py > data/visit_spectral.csv
python3 code/visit_discrepancy.py 20 > data/visit_discrepancy.csv
python3 code/mean_residuals.py > data/mean_residuals.csv
cc -O3 -Wall -Wextra -Werror code/verify_block_first_tail.c -o build/verify_block_first_tail
build/verify_block_first_tail
cc -O3 -Wall -Wextra -Werror code/clock_comparison.c -lm -o build/clock_comparison
build/clock_comparison 25 > data/clock_comparison.csv
python3 -m unittest discover -s code -p 'test_*.py'
```

The exponent-31 length enumeration requires about 8 GiB of working memory. Every
selected denominator in the doubling experiment is enumerated exactly;
"random" there refers only to selecting which denominators to check.
The 55 denominators in `data/selected_doubling.csv` were selected using
paired sampling and then enumerated exactly. Pass their `n` values as arguments
to `build/selected_doubling` to reproduce every recorded gap and capped check.

With SymPy installed, short trajectories can be counted exactly beyond the
range of full enumeration:

```sh
python3 code/short_counts.py 64 > data/short_counts.csv
```

This uses the reverse divisor graph, with checked integer factorizations, to
count odd numerators of lengths two and three. It verifies cap four for every
dyadic denominator through `2^63`; it does not compute the full mean there.
The ordinary test suite uses trial division and forward enumeration for its
independent checks and does not require SymPy.

The level-block calculation uses only exact integer arithmetic. Its data cover
all original exponents at each fixed remaining level through 12, because the
ancestor polynomials have finite degree. The level-12 calculation takes several
minutes; the ordinary tests use smaller independent checks. A slower independent check enumerates
the integer ancestors directly (about 79 million at level 11):

```sh
PYTHONPATH=code python3 - <<'PY_CHECK'
from level_blocks import AncestorPolynomials
from test_level_blocks import direct_forest
for level in range(2, 12):
    engine = AncestorPolynomials((1 << level)//3)
    assert engine.entrance_law(level) == direct_forest(level)
PY_CHECK
```

Rebuild the standalone papers with three passes in the `paper` directory.

```sh
(cd paper && export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 &&
  for file in uniform-mean mean-lower-bound average-length; do
    for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error "$file.tex" || exit 1; done
  done)
```

The research notebook is `paper/research.tex` and `paper/research.pdf`.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error research.tex
pdflatex -interaction=nonstopmode -halt-on-error research.tex
```

## Current findings

- A **one-sided valuation-drift criterion** would establish a linear upper
  bound: if the mean of `nonterminal steps - total valuation gain` on every
  odd grid is at most a constant `C`, then
  `Q_k <= k-1+C+(2-C)2^(-k)`. This condition is **unproved**. Exact drifts
  through exponent 27 have maximum `19/16`; paired samples through 4096
  remain small, but do not prove a uniform bound. On the controlled first
  `floor(c sqrt(k))` bands (`c < c_*`), the mean drift is now **proved** to
  converge exponentially to a constant in
  `(0.812426711415, 0.812426711416)`, for both odd and full-grid inputs.
  The proof uses the binary identity `1-v_2(q) = s_2(q)-s_2(q-1)`.
  The remaining-band drift is the unresolved step in this approach.
- **Proved second moments for the initial drift:** in the continuous digit
  model the drift is a stopped martingale plus a correction bounded between
  zero and two. Its variance is `2 alpha D + 2 kappa_V + C_2 + o(1)`,
  with explicit convergent constants. This variance asymptotic transfers
  to actual dyadic trajectories for `D = floor(c sqrt(k))` when
  `c <= 1.05760`, under either the full-grid or odd-input law.
  The joint Gaussian limit of visit count and drift holds in the larger
  range `c < sqrt(2/log(2))`; their limiting covariance per band is
  `2 alpha^2`. An exponential upper-tail bound for the continuous drift
  transfers in that larger range with an exponentially small additive error.
  These are initial-band results: **no full-trajectory martingale or drift
  bound has been established**. Exact cylinder calculations check the
  stopped-martingale identity and continuous moments; separate integer
  trajectory samples through exponent 16384 retain raw paired moments.
- A related **unproved full-trajectory criterion** is
  `E(drift^2) <= C E(nonterminal length) + C'`, with fixed constants.
  Together with the valuation budget, this would give
  `Q_k <= k + O(sqrt(k))`. Bounding only the square of the **positive part**
  of the drift is also sufficient. Exact enumeration verifies the stronger candidate
  with `C=2, C'=0` under both full-grid and odd-input laws for every
  `k <= 25`. This is finite evidence, not a proof for all exponents.
  The default C experiment uses about 256 MiB of memory; its raw integer
  totals are saved in `data/full_drift_square.csv`.
  The analogous bound on arbitrary odd initial segments is **false for
  every fixed pair of constants**: a congruence construction keeps mean
  nonterminal length at most two while squared drift grows without bound.
  A small factor-two counterexample occurs at denominator 4096 restricted
  to the 61 odd numerators at most 121 (squared-drift total 253 versus
  twice the nonterminal-count total 242). This does not refute the proposed
  bound on complete grids.
- The positive-part criterion also needs care on restricted inputs. Its
  factor-two version fails at `k=66` on the 23 odd numerators at most 45:
  squared positive drift totals 93, versus twice the nonterminal total 90.
  For a fixed numerator cap `M`, the remainder chains and nonterminal drift
  are periodic in the exponent after `2^k > M`, with period dividing the
  lcm of `ord_u(2)` over odd `u <= M`. Complete period enumeration proves
  a sharp factor `157/53` for every odd initial segment with `M <= 45`,
  covering **all exponents** in that fixed numerator range. The factor
  three fails just beyond it, at `M=47, k=46938` (totals 178 versus 171).
  A uniform positive-part bound for growing caps remains open, as does
  the weaker complete-grid bound needed for the linear upper estimate.
- Exact reductions: odd-numerator decomposition, arithmetic budget, reverse
  divisor graph, and the identity governing the change when a denominator doubles.
- **Proved iterated occupation limit for the actual rational grids:** at a fixed
  distance `d` below the initial odd-numerator scale, the mean number of visits
  converges as `k` grows to an explicitly computable `f_d`. Then `f_d` converges
  exponentially to `log(2)/(1+log(2))` as `d` grows. The proof retains the
  dependence between the Pierce digits and their valuations. **Exchanging these
  limits is unproved**, so this does not establish the mean asymptotic.
- **Proved uniformity across a growing range:** for every fixed
  `c <= 1.31982`, the sum of the absolute occupation errors over
  `1 <= d <= floor(c sqrt(k))` decays exponentially in `sqrt(k)`.
  The proof counts prefixes with small digit product and bounds the remaining
  probability by a product moment. Thus the actual mean number of visits in
  these bands is `alpha floor(c sqrt(k)) + kappa + o(1)`, with an explicitly
  defined constant `kappa`. This reaches square-root distance, **not** the
  order-`k` range needed for the full mean. Its resulting lower bound for the
  full mean is weaker than the previously known general lower bound.
- **Proved Gaussian law for initial-band counts:** for each fixed
  `0 < c < sqrt(2/log(2)) = 1.6986436005...`, let `D = floor(c sqrt(k))`
  and count the actual trajectory's visits in bands `1..D`. Centering this
  count at `alpha D` and dividing by `sqrt(sigma^2 D)` gives a standard
  normal limit, where `sigma^2 = log(2)(1+2 log(2)^2)/(1+log(2))^3`.
  The proof first analyzes the continuous clock, retaining the covariance
  between digit counts and valuation gains, and then transfers its law to
  the dyadic grid. This extends the range for **distributional** comparison;
  it does not extend the mean estimate above or assert convergence of
  actual variances. Samples through `k=16384` are separate finite checks.
- An **existing result in the predecessor project** limits full-prefix
  coupling: its [digit-law transition draft](../pierce-length-mean/paper/digit-law-transition.pdf)
  proves a Gaussian transition in total variation near
  `log(q) = sqrt(2 log(N))`. This is cited as an obstruction, not claimed as
  new here. It does **not** refute the mean prediction; a successful transfer
  must use less information than the complete digit record.
- A new **unproved capped-mean comparison** with the continuous valuation
  clock would give the sharp upper coefficient `limsup Q_k/k <= alpha`.
  Its first cap is proved exactly, and every fixed cap is now proved for all
  sufficiently large `k` (with a threshold depending on the cap). A quantitative
  version now proves the comparison simultaneously for every cap up to
  `exp(c log(k)/log(log(k)))`, for any fixed `0 < c < log(2)`, once `k`
  is sufficiently large. This exceeds every fixed power of `log(k)`, but
  remains sublinear. Exhaustive
  grid histograms and numerical model probabilities support all caps through
  `k=25`. The stronger stochastic
  domination is **false at k=7**, with an exact rational counterexample saved
  in `data/metric_clock_counterexample.json`. This clock retains the actual
  continuous digit/valuation dependence; it is distinct from the independent
  renewal model below. Conditioning on odd starting numerators also breaks
  the second capped inequality at `k=7`, so a componentwise comparison on
  initial valuation classes is unavailable.
- A primitive-prime-divisor construction proves that the number of odd
  length-two numerators grows faster than every fixed power of `k`. A
  primorial choice strengthens this: for any fixed `0 < c < log(2)` and
  `A > 0`, the count is eventually at least `k^(A R)`, where
  `R = floor(exp(c log(k)/log(log(k))))`. Together with a clock-tail bound,
  this proves the growing-cap result above.
  It gives no control for caps proportional to `k`, which are needed for the
  full mean.
- The same growing-cap comparison holds for caps `2..R` even after reducing
  the metric clock horizon by any integer `0..R`. This prevents a reverse
  comparison of **all** capped means from supplying a lower bound with a
  fixed or polylogarithmic horizon shift: cap two has the wrong sign.
  It does not rule out a bounded error for the uncapped mean. Integer
  certificates in `data/shifted_cap_certificates.json` verify finite
  sufficient criteria without enumerating the enormous grids.
- A limitation of the short-trajectory argument is now proved: for caps
  `t = floor(theta k)` with fixed `theta > 0`, the entire contribution of
  trajectories of length `o(log k)` is exponentially smaller than the
  continuous clock's capped deficit. Those short trajectories cannot alone
  prove the proposed comparison at linear caps; this does not refute it.
- The independent random model is rigorously reduced to an ordinary renewal
  process and its predicted coefficient is proved within that model. The missing
  transfer to actual rational trajectories is stated explicitly.
- An exact **entrance-block formulation** gives another route to a
  logarithmic upper bound. If the mean number of nonterminal visits during
  each remaining-exponent level is bounded uniformly under its actual entry
  distribution, then `Q_k = O(k)`. The proposed bound of 3 is **unproved in
  general**. A finite residue recursion now verifies the stronger bound
  `4430/2047` for every original exponent `k` at each level `2 <= K <= 12`.
  This is an all-`k` verification at those fixed levels: the proof bounds
  every possible ancestor exponent, and the exact coefficients stabilize
  by exponent 141. A separate enumeration of 79,138,083 ancestors confirms
  the level-11 counts. The level-12 calculation counts over three billion
  ancestors, with independent direct checks through original exponent 30.
  The unresolved step is a bound uniform in `K`;
  the finite verification alone does not bound the full mean.
- **One-sided certificates extend the bound of three through level 14,
  for every original exponent.** They also prove this bound separately
  for odd starting inputs at each exponent. The calculation keeps every
  initial state and every potentially negative ancestor contribution to
  `3*entries - visits`; it can omit other contributions because their signs
  are known. All coefficients of the resulting lower-bound polynomials
  are nonnegative for `2 <= K <= 14`. At level 14 the certificate has
  degree 72 and uses ancestor quotients only through 277, avoiding a full
  census of the much larger positive contributions. The proof and full
  integer arrays are in `paper/block-margin-certificates.tex` and
  `data/block_margin_certificates.json`. Tests compare coefficients with
  full inverse polynomials and with literal forward entry counts.
  This does not prove monotonicity or a bound uniform in the remaining
  level `K`; the linear upper bound for `Q_k` is still open.
- **An amortized criterion charges blocks to incoming exponent drops.**
  The first block gets charge one; later blocks get the valuation of their
  incoming even quotient. Total charge is at most `k-1` on every trajectory.
  Thus a uniform inequality `visits <= B*charge` would imply
  `Q_k <= 1+B*(k-1)`, and is weaker than a uniform mean bound per entry.
  A cutoff on incoming quotients gives exact certificates for every original
  exponent: bound 3 through remaining level 15, bound 4 at level 16, and
  bound 6 at levels 17 and 18. These also hold separately on odd inputs.
  This does **not** extend the unweighted entry-mean theorem beyond level 14.
  The proof is in `paper/block-charge-certificates.tex`; full coefficient
  arrays and independent trajectory/inverse-tree checks accompany the code.
  A uniform charge inequality, including its initial-block special case,
  remains unproved. Neither linear bound follows from these finite levels.
- **Quotient-conditioned block means are unbounded on actual dyadic grids.**
  At `(H,K,a)=(17,14,200)`, conditioning on entry through quotient `a`
  gives 10 original inputs with block length one and 58 with length four,
  hence mean `121/34 > 3`. Literal trajectories and inverse ancestor counts
  independently verify the histogram. More generally, a congruence lift
  isolates a single predecessor of an arbitrarily long block. This proves
  unbounded conditional means even with `H=K+1` and `v_2(a)=1`.
  Thus the proposed coefficient inequality cannot be proved by giving
  every exact-entry-quotient group a nonnegative contribution. Conditioning
  only on the quotient's valuation is a different question; neither that
  bound nor the aggregate bound of three is refuted. The construction is
  in `paper/entry-quotient-obstruction.tex`, with reproducible certificates
  in `data/entry_quotient_obstruction.json`.
- **Proved sharp dyadic divisibility of the Hankel invariants:** using
  [Davies's moment framework](https://hexagonmath.org/pdf/2610.00588v1),
  if the first `2r-2` remainders all have valuation `v`, then the positive
  integer invariant `I_r` is divisible by `2^(v+r-1)`. An explicit binary
  construction attains exactly that valuation for **every rank**, even
  with arbitrarily long following blocks of odd quotients. Thus parity
  alone does not force a larger divisor at high rank or in a longer block.
  The proof is in `paper/dyadic-hankel.tex`; certificates through rank 10
  are independently checked using the full positive tail measure and
  rational determinants. This does not control the source-weighted mean
  of the block lengths, which remains the missing upper-bound step.
- The full-grid entry means decrease with the original exponent in all
  complete checks through level 12. A proposed proof by monotonicity within
  the odd-input classes fails: at level 8, the conditioned mean increases
  from `266/193` to `347/251` between original exponents 12 and 13. Both
  forward enumeration and the ancestor calculation verify this exact
  counterexample. It leaves the full-grid comparison open.
- **Three stronger block comparisons are false on full grids.** At initial
  level 27 the exact mean is `149956490/67108863 = 2.23452586...`, exceeding
  the continuous first-even mean `1 + pi^2/8 = 2.23370055...`. At remaining
  level 27, increasing the original exponent from 27 to 28 also increases
  the conditional probability of a block of length at least six. A proposed
  factor-of-two decay of successive tails fails at `(k,K)=(23,17)`, and
  even at an initial level when `k=K=27`. Independent literal trajectories
  verify all three histogram witnesses. These examples refute neither the
  bound of three nor full-grid **mean** monotonicity. A new graph sweep
  verifies both mean properties for all 465 pairs `2 <= K <= k <= 31`;
  this is finite evidence, not a uniform theorem. Full counts, proofs, and
  rational certificates are in `data/block_tail_counts.csv`,
  `data/block_tail_counterexamples.json`, and `paper/block-tails.tex`.
- Summing entry tails over **all remaining levels** gives a weaker possible
  route to a linear upper bound. If these aggregate tails halve after the
  first step for every exponent, then `Q_k <= 1 + 3(k-1)`. The hypothesis
  remains unproved, although exact counts verify it through exponent 31.
  A proposed proof by checking each division time separately fails: at
  exponent 19, the counts with remaining block lengths 13 and 14 at time
  zero are 20 and 12. Independent literal trajectories and propagation of
  source counts verify this obstruction. The aggregate certificate and
  its precise finite scope are in `data/block_tail_global.json`.
- The discounted ancestor polynomial has exact uniform residue average
  `q`, but some realizable residues have weight at least
  `(2/3) q log_2(q) - O(q)`. Consequently a uniform pointwise bound by a
  constant times this average is impossible. Pointwise visit-to-entry
  ratios approach 4 along an explicit sequence, and an exact state
  `(K, mu) = (9, 77)` already has ratio `45/11 > 4`. These results rule
  out local substitutes for the summed entry comparison. A new prime-interval
  construction now rules out **every constant** in a pointwise discounted
  visit-to-entry comparison: along `q = 2^h` its maximum ratio is at least
  a constant times `q/(log(q))^3`. An exact realizable state at quotient
  128 and exponent 606 has ratio `150.3852198...`. This still does **not**
  refute the summed entry criterion. Complete unit-residue averages and
  direct enumeration of 40,584 ancestors in a smaller example independently
  check the construction; the unboundedness proof is analytic.
- **Proved a bound on terminal mass across all grids:** let `p_H(h)` be the
  probability that a uniform odd input of denominator `2^H` ends with a
  quotient at most `2^h`. Then `G_h = 2 + sum_H p_H(h)` satisfies
  `limsup G_h/h^2 <= log(2)/2`. This replaces the previous exponential
  upper bound by a quadratic one, using the digit-product budget and
  cylinder counts. Also `p_H(floor(c sqrt(H)))` decays exponentially in
  `sqrt(H)` for every `c < sqrt(2/log(2))`. These concern terminal quotients,
  and **do not bound the full mean linearly**. Exact inverse masses through
  `h=9` and forward terminal distributions through `H=27` check the finite
  identities. The new bound also makes the preceding unbounded-ratio
  construction explicit with the fixed unit `u=1` at every power-of-two cutoff.
- **Proved polynomial spikes in inverse weights.** A simpler large-prime
  construction strengthens the previous unboundedness result:
  `max_r F_q(r;1/2) >= (1/4 + o(1)) q^2/log(q)` and
  `max_r Omega_q(r) >= (sqrt(pi)/4 + o(1)) q^(3/2)/log(q)`.
  Thus neither normalized weight admits a uniform bound by any fixed power
  of `log(q)`. These residues are realized at actual nonterminal dyadic
  states. Along an unbounded sequence of exponents,
  `max_mu mu * P(visit mu) >> sqrt(k)/(log(k))^(3/2)`.
  This rules out even a harmonic envelope with any fixed power of `log(k)`
  as its coefficient. It does not bound the full mean: exceptional states
  can have very small total source probability. The proof is in
  `paper/prime-amplification.tex`; complete small-period checks and literal
  inverse trees verify the exact certificates through quotient 256.
  Bounds summed over complete numerator bands remain open.
- **Proved asymptotic for the uniform residue average:**
  `W_q = average_r Omega_q(r) ~ 2q/(1 + log(2))`. A Mellin transform and
  the Wiener--Ikehara theorem establish the limit. Replacing each actual
  visit weight by this average gives a baseline `B_k = alpha k + beta + o(1)`,
  with an explicit constant `beta` in the paper. The exact identity
  `Q_k = B_k + E_k` isolates the signed arithmetic discrepancy `E_k`.
  The original conjecture is equivalent to `E_k = o(k)`, which remains
  **unproved**. This result concerns averaged residues and does not assert
  uniformity of the actual dyadic states. Computations through `q = 2^20`
  and independent exact small-case checks accompany the analytic proof.
- **Proved persistent arithmetic bias:** conditioning the residue on zero,
  one, or two modulo 3 gives limiting visit weights per quotient
  `3c/4, 9c/8, 9c/8`, respectively, where `c = 2/(1+log(2))`.
  A three-state matrix product proves these limits. Consequently the
  residue weights do not concentrate around their unconditioned average.
  On the **actual dyadic grids**, this now transfers to an arithmetic
  occupation law through the first `D = floor(c sqrt(k))` bands for every
  `c < c_* = 0.9665940609...`. Divisible-by-three states contribute
  `alpha D/4 + kappa_3 + o(1)` visits there, compared with `alpha D/3`
  to leading order in the unconditioned residue baseline. Their signed
  discrepancy is `-alpha D/12 + O(1)`, and the complementary class has
  the opposite discrepancy; their sum is exponentially small in `sqrt(k)`.
  Consequently `liminf D_k/sqrt(k) >= alpha c_*/6 = 0.0659513395...`
  for the **absolute** discrepancy. This strengthens the earlier logarithmic
  lower bound and proves cancellation between arithmetic classes in the
  controlled initial bands. The remaining bands, `E_k = o(k)`, and both
  linear bounds for the full mean are still open. Exact marked counts
  through `k=27`, literal digit-subset enumeration, and forward trajectories
  independently check the finite calculations.
- **Proved stability under congruence conditioning:** for every odd modulus
  `m`, conditioning the baseline on the actual residue modulo `m` changes
  it by at most `(m-1) C_W/3`, uniformly in `k`, where
  `C_W = sup_q W_q/q <= 2`. The elementary bound `W_q <= 2q - 1` follows
  by coupling the nested independent-digit sums in the residue average.
  Thus every fixed modulus, and even any
  sequence of odd moduli `m_k = o(k)`, preserves the leading coefficient
  `alpha`. These are conditional residue averages, not actual visit weights.
- **A precise stopping reduction:** stop when the odd part first falls below
  `A`. This discards at most `floor(A/2)-1` nonterminal steps and at most
  `floor(log2(A-1))` quotient valuations on every trajectory. Consequently
  any cutoff `A_k = o(k)` preserves the target asymptotic. On this stopped
  region, conditional residue baselines still have leading term `alpha k`
  for odd moduli `m_k = o(k A_k)`; taking `A_k` near `sqrt(k)` permits
  `m_k = o(k^(3/2))`. The discrepancy from actual trajectories remains
  unproved. Alternatively, sublinear one-sided mean drift of
  `sum(1-v_2(q))` before stopping would give `limsup Q_k/k <= 1`.
  The new paired samples cover exponents 64, 256, and 1024 with cutoffs
  from 1 to 4096; they prove neither drift nor second-moment bounds.
- **Proved constant correction for the modulo-three baseline:** replacing
  `W_q` by the conditional average `V_q(mu 2^(-k) mod 3)` changes the full
  baseline by a quantity converging to
  `c/8 * (log(3)/2 - 1) = -0.06654676286...`.
  Summation by parts gives a uniform `O(1/A)` bound on the contribution
  from odd numerators `mu >= A`; the remaining finite sum determines the
  limit. Thus the persistent modulo-three bias changes the constant term
  but does not change the coefficient `alpha`. The residual discrepancy
  after this correction is still unproved to be sublinear.
- **Proved compatible residue profiles for all odd moduli:**
  `V_q^(m)(r)/q -> c H_m(r)` for each fixed odd `m`, including prime
  powers. The profile `H_m` is an explicit average over multiplication-by-two
  orbits. These profiles form a nonconstant martingale with uniformly
  bounded second moments and therefore have an `L^2` limit on the odd
  profinite integers. An exact second-moment formula is bounded by the
  convergent Romanoff sum `sum_{d odd} 1/(d ord_d(2))`.
  Every fixed-modulus baseline consequently has a constant correction
  `delta_m = c sum_{mu>=3 odd} (H_m(mu)-1)/mu`.
  **The full weights converge in `L^(1+eta)` for some `eta > 0`
  and have unbounded second moments. On actual dyadic grids
  the distributional result covers only the growing initial bands.**
  The new proofs are in `paper/residue-limit.tex`; independent exact checks
  cover affine transitions, ancestor counts, orbit moments, and conditional
  expectations under prime-power refinement.
- **Proved divergence at an exceptional residue orbit:** `H_m(1)` is
  nondecreasing when the odd modulus is enlarged by divisibility, and
  diverges along every cofinal sequence. For the product of primes
  `p <= X` with `p = 3 or 5 mod 8`, it is at least a positive constant
  times `log(X)`. The same holds at every integral power of two, including
  inverse powers. Thus the `L^2` residue limit cannot be substituted
  pointwise at terminal dyadic states. In fact
  `Omega_(2^k)(2^(-k)) = 2^(k+1)-1`: taking the exact dyadic limit first
  gives 2, whereas taking fixed-modulus limits first and then refining
  the modulus gives infinity. This uses the terminal odd part 1 and does
  not refute the mean conjecture. At the odd lcm through 43,
  `H_m(1) = 11.90904...` while its second moment is only `1.086013...`.
  Separately, `visit_moments.py` samples the full weights under uniform
  residues through quotient 8192 (about three minutes for the defaults).
  These samples do not prove a uniform second-moment bound and are not
  samples of actual dyadic trajectories.
- **Proved divergence of the full residue second moment:**
  `E_r[(Omega_q(r)/q)^2] >= c_0 sqrt(log(q))` for all sufficiently large
  `q`, with an absolute `c_0 > 0`. Thus the full normalized visit weights
  have no bounded second moment or `L^2` limit, even though every fixed
  congruence projection converges to the compatible `L^2` profile above.
  The proof retains a central valuation window, controls marked Fourier
  coefficients uniformly for growing odd moduli, and uses positive
  Ramanujan correlations to bound its energy from below. It is in
  `paper/visit-second-moment.tex`. Independent checks compare marked
  Fourier coefficients with complete ancestor periods, valuation masses
  with exact visit counts, and spectral cross terms with literal character
  sums. `data/visit_spectral.csv` contains finite reference-energy
  diagnostics, not actual second moments or evidence of an asymptotic rate.
  The [convergence proof](paper/residue-l1.tex) constructs smaller
  weights with convergent second moments and controls the mass lost
  in the cut. The bound for the untrimmed weights in `L^(1+eta)` uses
  a separate estimate that groups the words by count, divisor product
  and number of selections in exceptional bins. The [examples](data/residue_l1.json)
  include exact complete-period means through quotient 11. Their
  finite error uses the orbit profile at that period scaled to match
  the exact mean. Neither linear bound for the dyadic mean follows.
- Stochastic domination of entry block lengths by the real-input first-even
  law is also false: at initial level 28, the probability of a block longer
  than one is `93032786/134217727`, exceeding the metric value `log(2)` by
  more than `10^(-6)`. An exact divisor-sum identity isolates the discrepancy
  and proves convergence of this first tail at rate `O(2^(-K/2))`.
  Independent enumeration of all odd numerators verifies the counterexample.
  The separate mean counterexample at level 27 is given above; a uniform
  bound of 3 remains open.
- The candidate inequality `H(n) <= S(n)`, where
  `H(n) = sum_{m<=n} L(m,2n)` and `S(n) = sum_{m<=n} L(m,n)`, would imply
  `Q_k <= k/2 + 2^(-k)`. It survived the finite checks above, but is **unproved**.
- Another distributional shortcut fails: the odd-input length at denominator
  128 is not stochastically dominated by the full-grid length at denominator
  64 plus one. Of 64 inputs in each population, 14 new odd inputs have length
  greater than four, but only 13 old inputs have length greater than three.
  Literal forward trajectories independently verify the saved certificate.
  This does not refute the mean or capped-mean doubling comparisons.
- A stronger comparison caps every individual length at the same integer.
  It holds in exhaustive checks for every `n <= 100000` and every cap.
  **The first three caps are proved for dyadic denominators**, using the
  length-two trajectories of the Mersenne numerators `2^a - 1`.
  The next cap and an induction to all caps remain unproved.
- The fourth cap now has a sparse exact divisor-count formula and finite
  verification through denominator `2^63`. The notebook also characterizes
  length-two trajectories by the multiplicative order of 2 modulo the odd
  numerator. Neither result extends the comparison to unrestricted lengths.
- Exact structured-denominator checks come closer to equality: at
  `n = 103 * 2^17`, the normalized doubling gap is about `-0.01471`.
  Another 55 sample-guided selections were enumerated exactly; the closest
  is `n = 941 * 2^14`, with gap `-105267` or about `-0.006828` per numerator.
  Every cap also passed at these selected denominators.
  Paired sampling through exponent 62 shows fluctuations in consecutive
  mean increments; agreement of `Q_k/k` with the predicted constant does
  not justify assuming a limit for each increment.
- The pointwise shortcut `L(b,2^k) <= k` is **false**: at `k=29`, numerator
  `390601287` has length 31. Several stronger coupling shortcuts also fail.
  Domination for arbitrary power-of-two multipliers on a fixed numerator
  range fails too: the sums on `1 <= m <= 16` are 32 at denominator 65536
  and 31 at denominator 16.
- Larger samples now estimate the additive residual `Q_k - alpha*k`, with
  raw integer moments saved in `data/mean_residuals.csv`. It is near `-0.75`
  at exponents 512, 1024, and 2048. These data do not distinguish a bounded
  correction from a sufficiently slow unbounded one. Samples do not settle
  the asymptotic, either drift limit, or the doubling inequality.

The strengthened lower bound remains sublinear. The next tasks are to prove a uniform
entrance-block bound, control the signed doubling correction, or extend the
occupation estimate from square-root distance to the central bands at
distances proportional to `k`; see the notebook.

## References

- Erdős–Shallit (1991), https://doi.org/10.5802/jtnb.41
- Ahn (2026), https://arxiv.org/abs/2610.26594
- Shallit (1986), https://www.mathstat.dal.ca/FQ/Scanned/24-1/shallit.pdf

Research and code are being developed with OpenAI Codex. The scope of formal
verification is listed [here](verification/README.md). The main theorems
remain subject to independent mathematical review.
