# Initial bands at powers of two

Use the [band notation](README.md) and put $L=k\log 2$. Through band
$D$ let $U$ count visits, $G$ sum the valuations of the quotients
and $Z=U-G$ be the drift. The estimates depend on the observable.

| Observable | Range | Conclusion |
| --- | --- | --- |
| Mean count and drift for $D=\lfloor c\sqrt k\rfloor$ | $0<c\le1.31982$ | Exponentially small error without capping the count |
| Drift variance for $D=\lfloor c\sqrt k\rfloor$ | $0<c\le1.05760$ | Variance asymptotic |
| Count and valuation paths | $D\log(2+D)\le aL$ for small $a$ | Distributional comparison and estimates for capped counts |

## Occupation and the stopped record

[Section 9](../drafts/research.pdf#page=54) first takes $k\to\infty$ at
fixed $d$. The limit $f_d$ of $T_{k,d}$ then tends exponentially to $\alpha$
as $d\to\infty$. Exchanging this limit with a sum of $k-1$ terms is the
unresolved step.

The [stopped record](../drafts/sections/stopped-record.tex) keeps the
starting valuation and all the digits through band $D$. For the first row
of the table, the sum of the absolute occupation errors through $D$ is
exponentially small in $\sqrt k$. On the full grid,

$$
\mathbb E U=\alpha D+\kappa+o(1),\qquad \kappa=\sum_{d\ge1}(f_d-\alpha).
$$

The proof discounts possible future visits by the valuation already gained
when the digit product crosses a cutoff. For the [drift estimates](upper-bounds.md#valuation-drift)
the mean converges to $C_0$ on both the full and odd grids.

The full stopped record has a transition in total variation near
$D=2.87605\sqrt k$. See the [examples](../../data/stopped_record.json) and
[rational certificates](../../code/stopped_record.py). For a deterministic
digit cutoff $q$ the corresponding [transition](../october/digit-law-transition.pdf)
occurs near $\log q=\sqrt{2\log N}$. Both concern the complete list of
digits. Counts alone can be compared over longer intervals.

## Counts and gains at growing distances

For every fixed $0<c<\sqrt{2/\log 2}$ and $D=\lfloor c\sqrt k\rfloor$,
the count $(U-\alpha D)/(\sigma\sqrt D)$ has a standard normal limit,
where $\sigma^2=(\log 2)(1+2(\log 2)^2)/(1+\log 2)^3$.
The proof transfers the continuous law, retaining the covariance of counts
and valuation gains. Weak convergence alone gives no variance estimate.

Now let $D$ grow with $D\le c'k/\log k$ for sufficiently small $c'$.
The [initial process](../drafts/sections/initial-process.tex) stops when
the odd part first falls below $2^{k-D}$. On both grids, $U/D$ converges
to $\alpha$ in probability and $G/D$ converges to $\alpha$ in mean absolute
error. For fixed quotient valuation $v$ and log decrease at least $s\ge0$,
the corresponding count divided by $D$ converges in mean absolute error
to $\alpha 2^{-v-1}e^{-s}$ if $v+s>0$. Odd quotients with arbitrarily
small log decrease remain an obstacle to an uncapped mean estimate.

The [quantitative estimates](../drafts/sections/quantitative.tex) give
exceptional probability at most $\exp(-ct)$ for count and gain deviations
larger than $C\sqrt{Dt}$ uniformly through band $D$, provided
$t_0\le t\le\min(D,L^{0.22})$ and $D(t+\log(2+D))\le aL$.
For fixed $A>1$ the mean count capped at $D^A$ is asymptotic to $\alpha D$
at $D=\lfloor c_A k/\log k\rfloor$ for sufficiently small $c_A>0$.
The [checks](../../code/quantitative.py) compute joint moments by
propagating masses over a period and by solving simultaneous congruences.

The initial process gives a Gaussian limit after logarithmic averaging
over growing distances. The [joint distribution result](../drafts/sections/full-reset.tex)
gives a limit at a prescribed growing distance. At any fixed number of
distances the count and gain comparison holds in total variation with
any fixed power saving in $D$, taking $c'$ sufficiently small. The gain
has mean $\alpha D+\kappa_V-C_0+O(D^{-2})$ and variance
$(\sigma^2+2\alpha-4\alpha^2)D+o(D)$, with $\kappa_V$ depending on
the initial valuation law. The proof uses [Fourier averaging at small primes](../drafts/sections/spectral.tex)
and limits how well the final state can reveal an earlier large prime.
[Exact examples](../../data/full_reset.json) compare complete grids
and conditional second moments.

## Exponential errors and capped means

The [estimate at all odd primes](../drafts/sections/all-primes.tex) and
[transfer to the grid](../drafts/sections/exponential-law.tex) give error
$O(e^{-cH})$ for $H=\min(D,L/D)$ and $D\log(2+D)\le aL$.
The comparison keeps counts and valuation gains in successive blocks of
fixed binary width. In a coupling with the independent model the maximum
difference between paths through distance $D$ is $O(\log(2+D))$ with high
probability. The centered count and drift paths, scaled by $\sqrt D$ and
interpolated at times $d/D$, converge jointly to Brownian motion with the
covariance in [Section 14](../drafts/research.pdf#page=117).

For $D\le M\le D\exp(c'H)$ the mean count capped at $M$ is
$\alpha D+\kappa_V+O(\exp(-c''H))$ for small positive constants.
The valuation gain needs no cap. For the full count the exceptional
probability can exceed the reciprocal of the maximum count.
[Checks](../../code/test_all_primes.py) test the Fourier identities on
units of odd composite moduli and compare [block records](../../data/all_primes.json)
on small grids with the independent law.

The [integer-threshold data](../../data/initial_process.json) separate
exact small grids from seeded samples. For example, 500 samples at $k=4096$
through $D=3072$ gave 0.40963 visits and 0.40869 valuation gain per band.
This distance is far outside the proved range.
