# Supplement to *Mean length of finite Pierce expansions at a fixed denominator*

The Lean project checks several finite statements used in the proof. The paper
gives the analytic estimates and the main theorems. Neither asymptotic theorem
has been formalized. The Python examples test identities on small finite sets.

## Lean

Use Lean 4.35.0 and the Mathlib revision in `lake-manifest.json`.
With Elan installed, run the following commands from the directory containing
this file. Fetching dependencies on a new installation needs network access.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

The last command prints the axiom dependencies of the named results.
Only `propext`, `Classical.choice` and `Quot.sound` occur. All declarations
are in the namespace `PierceResidues`.

| In the paper | Lean file and results | Exact scope |
| --- | --- | --- |
| (2.2)–(2.4) | `PierceGrid.lean`, `affine_formula`, `inverse`, `grid_iff` | Given a strictly interior endpoint and an increasing list in the interval, the congruence is equivalent to the existence of a unique integer input. `Trace` uses the ordinary floor quotient and remainder. |
| (2.5)–(2.7) | `PierceResidues.lean`, `run_formula`, `run_admissible`, `compatible_iff`, `common_ending` | The new denominator and modulus, coprimality, and the overlap of two residue classes after any shared word of positive digits, with the lcm cleared. |
| (2.9) | `PierceResidues.lean`, `conductor_test` | The exact divisibility criterion for a Fourier block on a class. |
| Lemma 2.1 | `PierceSampling.lean`, `common_ending_bilinear` | Finite real linear combinations, using the arithmetic formula for overlap. The complex version in the text follows by sesquilinearity. |
| (3.5) to (3.7) | `PierceLifts.lean`, `Lifts.fiber_frame`, `Lifts.prime_fiber`, `Lifts.factor_bound`, `Lifts.phase_pull`, `Lifts.digit_unique`, `Lifts.insert_projection` | Sum of projection energies on one fiber, phase transport with the common phase removed, cancellation bound, unique digit residue and insertion of a projection in the inner product. The summed estimate (3.7) is a written argument. |
| (4.6) to (4.8) | `PierceLow.lean`, `local_sum_bound`, `ramanujan`, `amplitude_phased`, `ideal_contraction` | Ideal low-conductor iteration for bounded input coordinates, with a primitive root at each conductor and multipliers of modulus at most one that may depend on both conductors at every step. Includes the centered case. |
| (4.10) | `PierceDigits.lean`, `equal_digit` | Pair of classes after the same digit with a shared uniform residue on 1 through n. |
| (4.12) to (4.15) | `PierceEnding.lean`, `Ending.iteration`, `Ending.cap_bound`, `Ending.sum_ending` | Iterates an assumed one-step norm inequality for real coefficients. The final cutoff can depend on the output divisor. |
| (4.15) | `PierceDigits.lean`, `digitWeight_half`, `average_test`, `digitEnding_cost`, `ordered_tail` | Specializes the iteration to the digit weights, denominators, divisor tests and the exact harmonic factors. |
| Lemma 5.1 | `PierceInitial.lean`, `competitor`, `initial_progression`, `same_progression`, `initial_divides` | Integer lifts of the reverse choices, the unit coefficient and the single progression for the preceding digit, and pairwise coprimality of the recovered factors whose product divides the initial numerator. |
| (6.7) | `PierceSampling.lean`, `progression`, `overlap_discrepancy`, `sampling` | A discrepancy of at most one for a progression, followed by the signed second-moment estimate for real coefficients, with the residue energy defined as a double sum of overlaps. |
| After (6.7) | `PierceTransfer.lean`, `sample_abs`, `sample_records` | Absolute error on open grids with varying denominators and moduli. Each record has its own index set. The bound on the total mass of the coefficients and the upper bounds on the moduli are hypotheses. |
| Section 6.4 | `PierceTransfer.lean`, `Transfer.contraction`, `Transfer.mixing`, `Transfer.accumulate`, `Transfer.restore` | Unweighted finite laws on states with possible discards, prefix weights with sum at most one, sum of replacement errors and restoration of omitted mass. The identification of the actual transitions and prefix laws is done in the paper. |

`Cell.den` is the current denominator, `Cell.modulus` the period of the
normalized class and `Cell.phase` its integer residue. A class is evaluated at
the rational grid point `k/n` by testing `k ≡ n * phase (mod modulus)`.
There is no need to construct the full product of the p-adic integers in Lean.

In `Lifts.phase_pull`, take D = ab, g = ha, m = Khab and l = Kb,
with a and b equal to D₁ and D₂ of Lemma 3.2. The variable t indexes
the lift x + Kht modulo m. The complex root z is primitive of order D.
After dividing out the phase common to the fiber, r in Lean denotes the
net frequency r − q in the paper. The hypothesis on s is the congruence
s·cg = r modulo b with that net frequency. The factor on the lost
coordinates has its own estimate `Lifts.factor_bound`. All the prime
and composite cases use counting measure.

In `ordered_tail`, index zero means stage three of the manuscript
or stage four when the iteration is restarted in the centered case. The
function `F j R c` represents the norm of the linear combination with
coefficients `c`. The hypothesis `hi` is the one-step inequality with
the diagonal written as a weighted root mean square. It is an assumption
of this finite result. The paper proves it using the Fourier estimates.
Here `Y a` is the left boundary of the bin of digit a, `keep` incorporates
all exclusions at a divisor, and the extra digit zero has weight zero.
The finitely many relevant cutoffs can be extended to every natural
number by setting the norm to zero off the set of cutoffs and `keep`
to false for all unavailable digits. The real coefficients suffice
because the iteration begins with one output indicator and pulls it
back by multiplication by divisibility indicators.

The sampling and transfer files use real signed sums and unweighted
laws. Section 6.4 also uses complex weights of modulus one. The triangle
inequality for complex sums and the expansion with conjugation in (6.7)
are applied in the written proof. The finite tests check the additional
weight identities used in Sections 4.1 and 6.5.

## Exact finite tests

Use Python 3.10 or later with the standard library. Run from the parent
directory of this file, alongside `code/` and `data/`.

```sh
python3 -B -m unittest discover -s code -p 'test_uniform*.py' -v
python3 -B code/uniform_mean.py | cmp - data/uniform_mean.json
```

- `test_uniform_phases.py` checks (3.5), the change of phase in Lemma 3.2,
  cancellation at each prime including 2, and the entries of (4.6) on a full
  period. It compares integer coefficients of roots of unity and indices of
  input basis vectors. There are no floating point tolerances.
- `test_uniform_mean.py` tests inverse word counts against literal division,
  propagation through moving junctions, independent word probabilities,
  cutoffs with equality, overlapping count tests and cumulative gcd cuts.
- `test_uniform_initial.py` enumerates reverse choices and auxiliary divisors,
  computes both sides of the second moment identity by independent methods,
  and tests the exceptional bins with a changing denominator. It also checks
  the closed-interval cover in the proof of Theorem 1.1.
- `test_uniform_weights.py` checks the divisor expansion in (4.5)
  before truncation, with monomials represented by integer exponent vectors.
  It tests the clipped exponents and complement tests of Section 6.5 and
  recovers the joint record including the starting gcd by summing over
  subgrids. The comparison uses direct division on the original grid.
- `uniform_mean.py` reports ten exact calculations. `cutoffs` gives the cell
  boundaries. Each entry in `windows` gives the indices of the left
  boundary, junction and right boundary of a comparison. Right boundaries
  can repeat while the junction moves. Each entry in `bounds` gives the
  two indices for a range of cells and lower and upper limits on its
  total count. The limits can test overlapping ranges. The value of
  `cap` bounds the cumulative gcd. Each
  `overlap_errors` entry is a sum of absolute differences at one replacement,
  retaining the ending numerator. `last_error` drops the final numerator and
  compares the remaining actual interval with its independent word law.
  `error_bound` is the sum of those costs and `actual_error` is the observed
  sum of absolute differences after projection. `grid_mass` and `model_mass`
  are the retained masses. The code neither fills in omitted paths nor
  renormalizes the retained measures.

These examples test the logic of the transfer. Their small cells, grid sizes
and cutoffs are chosen to permit enumeration. They give no quantitative bound
on the constants or threshold in Theorem 1.2.
