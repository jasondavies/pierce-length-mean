# Supplement to *A $\log N/\log\log N$ lower bound for the mean length of finite Pierce expansions*

**The main results are formalised in Lean 4.35.0.** Start with
[`PierceResults.lean`](PierceResults.lean). Its two theorems display
the averages, exceptional fractions and comparisons on the full and
coprime grids. Neither theorem assumes an analytic estimate. The file
also imports every supporting proof. See the [result list](#results-in-manuscript-order),
[build instructions](#building-and-inspecting-the-results) and
[index of numbered equations](#index-of-numbered-equations).

The [integer recursion](PierceWords.lean) counts the last division.
The [record and distances](PierceAtomLaws.lean) use the full digit list
below the cutoff, half-open cells and the sum of absolute differences
over the union of the two supports. The [model](PierceObservable.lean)
uses independent selections with probability 1/(a+1). In the joint
comparison the starting gcd has its original distribution and is
independent of these selections.

## Results in manuscript order

Each link opens the source of the indicated declaration. Names in this
table are relative to `PierceResidues.Paper`.

| Result | Lean declaration |
| --- | --- |
| Theorem 1.1, means and lower tails | [`mean_and_tail`](PierceResults.lean) |
| Consequences at √L and L/S | [`root_tail`, `log_power_tail`](PierceTailScales.lean) |
| Obstruction to comparing entire words | [`word_escape`, `gridSupport_limit`](PierceWordEscape.lean) |
| Theorem 1.2, both grids, termination and the joint law | [`comparison_explicit`](PierceResults.lean) |
| Deduction of Theorem 1.1 from Theorem 1.2 | [`main_of_comparison`](PierceMean.lean), [`tail_margin`, `mean_margin`](PierceMeanMargin.lean) |
| Normal limit (1.3) | [`normal_limit`](PierceNormal.lean) |
| One coupling for all smaller cutoffs | [`simultaneous`](PierceSimultaneous.lean) |
| Independent selections for a real input | [`real_selection`](PierceSelections.lean) |
| Lemma 2.1, a common ending | [`common_word_inner`](PierceOverlap.lean) |
| Lemma 3.1, small gcds | [`small_gcd_cancellation`](PierceOrderedBins.lean) |
| Lemma 3.2, pulling back a phase | [`signed_unit_pull`](PierceSignedPull.lean) |
| Lemma 3.3, summing projections | [`rational_projection`](PierceRationalPhase.lean) |
| Lemma 3.4, distinct final digits | [`distinct_last_digits`](PierceDistinctBins.lean) |
| Proposition 4.1, all three ordered estimates | [`ordered_estimates`](PierceProposition.lean), [`ordered_powers`](PierceSharpOrdered.lean) |
| Lemma 5.1, the initial norm | [`initial_norm`](PierceEarly.lean) |
| Section 6, weighted comparison on every qualifying subgrid | [`weighted_comparison`](PierceWeightedComparison.lean) |

## Building and inspecting the results

With Elan installed, run the following commands from the directory
containing this file. The toolchain and dependency revisions are pinned.
Fetching them on a new installation needs network access.

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import PierceResults
open PierceResidues.Paper
#print equations len
#check mean_and_tail
#check comparison_explicit
#print axioms mean_and_tail
#print axioms comparison_explicit
LEAN
```

For a source rebuild and kernel replay run

```sh
python3 -B verify.py --replay
```

This rebuilds all 229 proof modules in a fresh directory with warnings
treated as errors. It checks that `PierceResults` imports all of them and
that [`Axioms.lean`](Axioms.lean) lists every public theorem in the source
format used here. It checks 1,880 axiom lists and replays the local
modules with Lean's own `leanchecker`. Only `propext`, `Classical.choice`
and `Quot.sound` occur. Use `--packages PATH` to supply an existing
directory of compiled dependencies matching `lake-manifest.json`, or
`--audit-only` to check an existing Lake build without recompiling.

### Checking the dependencies as well

On Linux the toolchain can export the proof terms and all their
dependencies, then run six kernel checks in isolation. This optional
step requires Bubblewrap with working user namespaces or an appropriate
system installation. The export takes about 510 MiB. Choose a new
output filename.

```sh
out=$(mktemp -d)
python3 -B verify.py --replay --export "$out/proofs.ndjson"
lake check --from-export="$out/proofs.ndjson" --paranoid
```

The first command checks that the export contains all the named results,
checks the axiom names and prints its SHA-256 digest. The second command
checks the exported terms with Lean's default and paranoid kernels,
Lean4Lean, nanoda, con-leche and con-ron. This second command alone checks
only the supplied file. Regenerating it from the sources is what connects
it to the proof modules. The project and the archives do not include
precompiled proofs.

## Index of numbered equations

These are entry points for the formulas, including the definitions used
in them. An estimate may be split across declarations or proved in a
stronger form. In particular the residue spaces use finite Fourier
coordinates with a bound large enough for the words under consideration.
Names are relative to `PierceResidues.Paper` unless written in full.

| Equations | Lean sources |
| --- | --- |
| (1.1) | [`len`](PierceWords.lean), [`cut`](PierceWords.lean), [`full_trace`](PierceExpansion.lean), [`pierce_expansion`](PierceExpansion.lean) |
| (1.2) | [`mean_and_tail`](PierceResults.lean) |
| (1.3) | [`normal_limit`](PierceNormal.lean) |
| (2.1) | [`real_law`](PierceRealLaw.lean), [`independent_mass`](PierceObservable.lean), [`real_selection`](PierceSelections.lean) |
| (2.2–2.3) | [`PierceResidues.den_period`](PierceResidues.lean), [`PierceResidues.scaled_formula`](PierceGrid.lean), [`gain_dvd_remainder`](PierceIntervals.lean) |
| (2.4) | [`PierceResidues.grid_iff`](PierceGrid.lean), [`word_endpoint`](PierceAtoms.lean) |
| (2.5–2.6) | [`push_wave`](PierceDigitMap.lean), [`sequenceMap_wave`](PierceWordMap.lean) |
| (2.7) | [`common_word_inner`](PierceOverlap.lean) |
| (2.8–2.9) | [`row_transport`](PierceDigitMap.lean), [`preunit_val`](PierceDigitMap.lean), [`PierceResidues.conductor_test`](PierceResidues.lean) |
| (2.10) | [`prime_log_sum`](PierceMertens.lean), [`mertens`](PierceMertens.lean) |
| (2.11) | [`divisor_power_mean`](PierceDivisorPowers.lean), [`divisor_maximum`](PierceDivisorPowers.lean), [`multiplicative_moment`](PiercePolynomial.lean) |
| (3.1–3.2) | [`regular`](PierceRegular.lean), [`largeSign`](PierceSigns.lean) |
| (3.3) | [`Packet.basic`](PiercePacketSum.lean), [`Packet.parts_energy`](PiercePacketSum.lean), [`Window.average_bound`](PierceBinOperators.lean) |
| (3.4) | [`PierceResidues.Fourier.moment`](PierceFourier.lean) |
| (3.5–3.6) | [`PierceResidues.Fourier.unit_frame`](PierceFourier.lean), [`signed_unit_pull`](PierceSignedPull.lean) |
| (3.7–3.8) | [`rational_projection`](PierceRationalPhase.lean), [`kick_slice`](PierceTarget.lean) |
| (3.9–3.10) | [`Window.average_row`](PierceBinOperators.lean), [`distinct_last_digits`](PierceDistinctBins.lean) |
| (3.11–3.12) | [`Window.last_squares`](PierceLastEnergy.lean), [`Window.split_squares`](PierceLastEnergy.lean), [`Window.projected_squares`](PierceLastEnergy.lean) |
| (4.1–4.2) | [`keepFactor`](PierceSelected.lean), [`Window.advance`](PierceMove.lean), [`Window.frame`](PierceFrame.lean) |
| (4.3–4.4) | [`ordered_estimates`](PierceProposition.lean) |
| (4.5) | [`unit_sieve`](PierceUnitSum.lean), [`symbol_trivial`](PierceNormalization.lean) |
| (4.6–4.7) | [`model_row`](PierceModel.lean), [`Slot.low_error`](PierceReject.lean) |
| (4.8) | [`PierceResidues.ideal_contraction`](PierceLow.lean), [`PierceResidues.Refined.refined_ideal`](PierceRefined.lean) |
| (4.9) | [`Window.leave_low`](PierceSharpExit.lean), [`lowCost_bound`](PierceSharpCost.lean) |
| (4.10–4.11) | [`Window.diagonal_sum`](PierceDiagonalSum.lean), [`Window.diagonal_bound`](PierceDiagonalSum.lean) |
| (4.12–4.13) | [`Window.one_step`](PierceSharpRecurrence.lean) |
| (4.14–4.15) | [`Window.two_plus`](PierceDiagonalSum.lean), [`Window.whole_ending`](PierceWholeEnding.lean) |
| (5.1) | [`initial_norm`](PierceEarly.lean) |
| (6.1–6.2) | [`tilt_step`](PierceTilt.lean), [`gain_budget`](PierceBudget.lean) |
| (6.3) | [`Tiling.total_rare`](PierceRare.lean) |
| (6.4–6.5) | [`comparison_norms`](PierceLocalRates.lean) |
| (6.6–6.7) | [`sampling_identity`](PierceGridAtom.lean), [`complex_sampling`](PierceComplex.lean) |

## Correspondence with the manuscript

The following table gives entry points into the proofs. In the five
modules `PierceFourier`, `PierceProjection`, `PierceSpectrum`,
`PierceOrdered` and `PierceRefined` the namespaces are `Fourier` for
the first four and `Refined` for the last, inside `PierceResidues`.

| In the paper | Lean file and results | Exact scope |
| --- | --- | --- |
| Section 1 | `PierceWords.lean`, `Paper.cut_spec`, `digits_card`, `diameter`, `cylinder_bound` | The actual recurrence, closed word cylinders including terminations, and their grid-point bound. |
| Section 1 | `PierceExpansion.lean`, `full_trace`, `pierce_expansion` | Strict increase, length and the alternating sum for the complete digit list. |
| Section 1 | `PierceObservable`, `PierceAtomLaws`, `PierceResults` | `below_cutoff` and `lastDigit_iff` relate the prefix to the complete digit list. `gridDistance_iff` and `jointDistance_iff` identify the dual estimates with sums over atoms. |
| Theorem 1.1 | `PierceMeanMargin`, `tail_margin`, `mean_margin` | The proof reaches j ≤ L/(99 S) and the means are at least (1−ε)L/(99 S) for every fixed ε > 0 and all sufficiently large N. |
| Section 1 | `PierceTailScales.lean`, `root_tail`, `log_power_tail` | Exponential decay at every fixed multiple of √L and arbitrary log-power decay at a sufficiently small multiple of L/S. |
| Section 1.1 | `PierceDisjoint`, `PierceWordEscape`, `sparse_words`, `word_escape`, `gridSupport_limit` | The independent probability of any N words tends to zero if log X ≥ bL/S for some fixed b > 0. |
| (1.3) | `PierceCharacteristic`, `PierceBernoulli`, `PierceGaussianExponent`, `PierceCharLimit`, `PierceNormal`, `normal_limit` | Weak convergence of the normalized count to the standard normal along every allowed sequence with N and X tending to infinity, including varying choices of grid. |
| After (1.3) | `PierceTransport`, `PierceMatch`, `PierceGridCoupling`, `PierceCellTail`, `PierceSimultaneous`, `simultaneous` | Joint masses with both marginals, matching records and count discrepancies at most 2(B+3) S/log S at every cutoff, except with probability O_B(L^(−B)). |
| Section 2.1 | `PierceRealTrace`, `PierceRealLaw`, `inverseReal_trace`, `real_law`, `cylinder_union` | The real floor algorithm on open cylinders, their Lebesgue measures, and full mass of the disjoint union. |
| Section 2.1 | `PierceSelections`, `selection_probability`, `mean_count`, `real_selection` | The product formula for prescribed successes and failures on any subset of [A,X), the expected count and the measure of the corresponding real cylinders. |
| (2.1) and Section 1 | `PierceIndependent.lean`, `generating`, `mass_mul`, `moment`, `mu_bounds`, `small_count` | Exact product law for finite words, arbitrary tests that factor over digits, and Chernoff bounds. |
| Short lengths | `PierceShort.lean`, `short_tail` | For every positive N and j with 16j² ≤ log N on both grids. Rounding and conditioning constants are explicit. |
| Theorems 1.1 and 1.2 | `PierceStatements.lean`, `Main`, `Comparison`, `count_test` | Precise statements, dual formulation of the distance, and the test extracting the total count. |
| Theorem 1.2 implies Theorem 1.1 | `PierceMean.lean`, `main_of_comparison` | Both means with constant 1/100 and the uniform lower tails, given the comparison. |
| (2.4) and small cutoffs | `PierceInterior.lean`, `endpoint_iff`, `openWord_count`, `openWord_discrepancy` | Exact open-word fiber of the actual algorithm and discrepancy of at most one using the physical remainder. |
| Section 6.2 | `PierceDirect.lean`, `retain_words`, `direct_words`, `direct_termination` | Full-word comparison on the full grid for 16(log X)² ≤ log N, also allowing changes on non-interior outputs. |
| Section 6.5 | `PierceSubgrid.lean`, `cut_scale`, `joint_invert`, `joint_reduced` | Inversion of a test of the starting gcd by subgrids with cost τ(b)/b, followed by conditioning. |
| Sections 2.4 and 6.5 | `PierceDivisors.lean`, `eventually_log_tau`, `subgrid_cost`, and `PierceHarmonic.lean`, `harmonic_bound`, `reduced_cost` | Subpower divisor bound, sixth-power bound, reciprocal divisors and the cost of conditioning. |
| (2.10) | `PierceMertens`, `prime_log_sum`, `mertens`, `prime_harmonic_divisors` | The reciprocal prime sum differs from log log x by at most 4 for x ≥ 3. The sum over primes dividing N is bounded by log S + log 28 for large N. |
| (2.11) and its refinement | `PierceLocalSeries`, `PiercePolynomial`, `PierceDivisorPowers` | `divisor_power_mean` gives exponent 2^b and `divisor_maximum` gives exp(21 T/log T). For multiplicative B with the stated prime and prime power bounds, `multiplicative_moment` gives exponent v². |
| Theorem 1.2 | `PierceInversion.lean`, `uniform_lift`, `comparison_short` | Uniform transfer given the subgrid laws with the original gcd. All conclusions in the range 17(log X)² ≤ log N, with error 12 exp(−L/(800 log X)). |
| Section 6.5 | `PierceWeights.lean`, `weighted_extend`, `recover_grids`, `comparison_of_large`, `main_of_large` | Recover the original product gcd one prime at a time with finite Fourier tests. Reduces the main theorems to `LargeComparison`. |
| Sections 2.1 and 6.4 | `PierceIntervals.lean`, `realLaw_split`, `cut_append`, `tail_join`, `tail_interior` | Concatenation of real words and grid paths, including rescaling after division by the removed factor. |
| Section 6.4 | `PierceRun.lean`, `run_continue`, `fresh_continue`, `hybrid_step` | The actual complex-weighted experiments on open grids. The counts, factor and numerator determine the continuation. |
| Section 6.4 | `PierceOmissions.lean`, `segment_chain`, `interiorLaw.restore`, `interiorLaw.terminate` | Combine any chain of local comparisons and restore the full grid, with an explicit prefix loss. |
| (6.6) | `PierceGridAtom`, `sampling_identity` | At each numerator in the open output grid, the signed mass for a given record is the residue density times the grid spacing. |
| (6.6) | `PierceAtoms.lean`, `run_atoms`, `fresh_atoms`, `pair_identity` | Exact residue formulas for both experiments on a retained set of words. |
| Section 6.4 | `PierceRetain.lean`, `Retain.pair`, `Retain.last` | Remove restrictions locally using the real loss and a bound on the product of retained digits. Includes the final interval. |
| (6.7) and Section 6.4 | `PierceComplex.lean`, `complex_sampling`, `sample_family`, `residue_transfer` | Complex sampling summed over records, converting a bound for the sum of residue norms into a comparison on the retained grid. |
| Section 6 | `PierceWeightedAtoms`, `PierceWeightedComparison`, `weighted_comparison` | The sum of absolute differences for complex measures on each subgrid of denominator M dividing N with log M ≥ 0.99 L. Also bounds the probability of early termination on each such grid. |
| (6.1)–(6.2) | `PierceTilt.lean`, `tilt_step`, `tilt_general`, `tilt_small`, and `PierceBudget.lean`, `gain_moment`, `prefix_loss` | The harmonic estimate with von Mangoldt weights, and the cost of a denominator below exp(0.90 L) on any prefix of a permitted subgrid. |
| Section 6.1 | `PierceFixed.lean`, `fixed_budget` | The harmonic cost of a large individual gcd at any T ≥ exp(0.04 S). |
| Section 6.1 | `PierceFixedTilt`, `tilt_fixed` | For θ = 0.001 the tilted sum is at most (1+log X) exp(3 L^0.002). |
| Section 6.2 | `PierceCounts.lean`, `prob_left`, `prob_right`, `upper_loss`, `lower_loss` | Real count tails with explicit rates and their marginal laws on subintervals. |
| Sections 6.2–6.4 | `PierceLocal.lean`, `residuePair.bound`, `last_interval` | Remove count restrictions, bound the sampling and omission errors, and compare the last interval without a residue hypothesis. |
| Section 6.2 | `PierceScales.lean`, `schedule_exists`, `Schedule.product_pair`, `Schedule.product_final` | A complete choice of the comparison intervals, including all rounding and product margins. |
| Section 6 | `PierceCombine.lean`, `LocalEstimates`, `large_of_local`, `comparison_of_local`, `main_of_local` | Deduce the two main theorems from the two local residue estimates at the initial and later scales. |
| Section 2.3 | `PierceCoordinates.lean`, `additive_resolution`, `wave_inner`, `synthesis_norm` | Additive Fourier decomposition by conductor. The Euclidean norm of the sum of class vectors is the square root of the sampling Gram form. |
| (2.8)–(2.9) | `PierceDigitMap.lean`, `phase_preunit`, `row_transport`, `push_wave` | Exact digit operator on the admissible blocks, including the sign in the phase. |
| Lemma 2.1 and (4.10) | `PierceBasis.lean`, `spike_formula`, `wave_induction`, and `PierceIsometry.lean`, `push_inner`, `push_diagonal` | General admissible vectors with conductor bounds. The uniform residue is common to the entire combination. |
| (2.6) and Section 6.3 | `PierceWordMap.lean`, `word_norm_sq`, `word_uniform`, `pair_center` | Products of the digit operators on actual words, and the exact centering identity for a pair. |
| Sections 6.2–6.4 | `PierceRecords.lean`, `pair_cost_eq`, `PierceExtract.lean`, `allPhases.extract_all`, and `PierceInventory.lean`, `extract_exp` | Finite cyclic averaging recovers the cell counts. The number of histograms costs at most exp(0.00005 v) at width v with the upper count test. |
| (2.2)–(2.4) | `PierceGrid.lean`, `affine_formula`, `inverse`, `grid_iff` | Given a strictly interior endpoint and an increasing list in the interval, the congruence is equivalent to the existence of a unique integer input. `Trace` uses the ordinary floor quotient and remainder. |
| (2.5)–(2.7) | `PierceResidues.lean`, `run_formula`, `run_admissible`, `compatible_iff`, `common_ending` | The new denominator and modulus, coprimality, and the overlap of two residue classes after any shared word of positive digits, with the lcm cleared. |
| (2.9) | `PierceResidues.lean`, `conductor_test` | The exact divisibility criterion for a Fourier block on a class. |
| Lemma 2.1 | `PierceSampling.lean`, `common_ending_bilinear`, and `PierceOverlap.lean`, `common_word_inner` | Real linear combinations of class densities and complex vectors on all admissible conductors. The ambient conductor bound must allow the entire common word. |
| Section 3.1 | `PierceEuler`, `PierceOmega`, `PierceLargePrimes`, `PierceRegular`, `PierceScale` | Finite Euler product estimates, a uniform upper bound for the harmonic prime sum, both digit exclusions, and the count of eligible divisors at conductors up to exp(T⁵⁰). The square test here discards digits divisible by a square ℓ² with log ℓ > 0.0005T. This is the second test in (3.1). |
| (3.3) | `PiercePacket`, `PierceRows`, `PiercePacketSum`, `Packet.basic`, `Packet.parts_energy` | The norm and separate squared energies for a bin and any block coefficients bounded by the original probabilities. See the support and normalization hypotheses of `Packet`. |
| Lemma 3.3 | `PierceTarget`, `PierceSliceSum`, `Packet.projection` | The full sum in (3.7), for 0.02 ≤ β ≤ 0.70, with a divisor-compatible phase system. The zero phase and all fractions used in Lemma 3.4 satisfy these conditions. |
| Lemmas 3.1 and 3.3 | `PierceRationalPhase`, `PierceBinOperators`, `PierceOrderedBins` | Rational phases with the stated coprimality conditions, and the bin estimates for complex block multipliers, both individually and in ordered averages. |
| Lemma 3.2 | `PierceSignedPull`, `signed_unit_pull` | Signed integer frequencies r,q and construction of the phase (r−q)/(cg) modulo D₂. |
| Lemma 3.4 | `PierceDistinctBins`, `distinct_last_digits` | The two windows, cutoffs, inputs and block multipliers may differ. The decay factor is exp(−0.001 T). |
| (3.11)–(3.12) | `PierceDigitEnergy`, `PierceRowFamily`, `PierceLastEnergy` | `Window.last_squares` bounds the sum over final digits. `Window.split_squares` separates the input components and `Window.projected_squares` allows any finite set of rational phases. |
| Lemma 3.4 | `PierceSeparation`, `PierceRouted`, `wide_pairing`, `close_pairing` | Squarefree projection divisors in both cases, including their size, and exact preservation of the actual pairing on projection. |
| Lemma 3.1 and (3.4) | `PierceFourier.lean`, `moment`, `multiplicity`, `exceptional`, `matrix_vanish` | Character moment, ordered product multiplicities, count in each coset, and vanishing between cosets. |
| Lemma 3.1 | `PierceSpectrum.lean`, `projected_character`, `matrix_sharp`, `eligible_spectrum`, `eligible_lift`, `small_gcd`, `large_gcd`, `blocks_counting` | At three fixed conductors, the two exceptional-set estimates, the phased lift and the scalar factors. See below for the hypotheses. |
| Lemma 3.1 | `PierceMoments`, `PierceLevel`, `PierceAttenuation`, `PierceSpectral` | The choice of the moment order, the bound n^(1/10) in each coset, and both gcd cases in normalized energy. |
| Lemma 3.1 | `PierceAlphabet`, `PierceBlocks`, `PiercePath`, `PierceColumns`, `PierceSigns`, `Packet.minus_high` | Rescaling the actual digits in a bin at each gcd, the two phased lifts, and both conductor sums. The estimate allows arbitrary deletions and complex coefficients bounded by the bin weights. |
| Lemma 3.4 | `PiercePrices`, `PiercePrior`, `PierceLast`, `PierceLeads`, `PierceDistinct`, `Leads.distinct` | The sum in (3.10) with rate exp(−0.001T). The preceding average can be any combination satisfying `Prior`, proved for a large-gcd bin and preserved by combinations with total absolute weight at most one. |
| (3.5)–(3.8) | `PierceFourier.lean`, `unit_frame`, and `PierceProjection.lean`, `unit_pull`, `digit_projection`, `unit_phase_average`, `replace_input` | The frame identity on the unit group for any divisor, the phase and norm estimates for squarefree divisors, and the average at a given bound per phase class. |
| Lemma 3.4 | `PierceFourier.lean`, `distinct_change`, `paired`, `fiber_control` | The unit condition and sign for the distinct digits, and Cauchy–Schwarz with supplied multiplicities. |
| (3.5) to (3.7) | `PierceLifts.lean`, `Lifts.fiber_frame`, `Lifts.prime_fiber`, `Lifts.factor_bound`, `Lifts.phase_pull`, `Lifts.digit_unique`, `Lifts.insert_projection` | Sum of projection energies on one fiber, phase transport with the common phase removed, cancellation bound, unique digit residue and insertion of a projection in the inner product. The proof of (3.7) uses the unit-group version in `PierceProjection`. |
| (4.5) | `PierceMask`, `PierceLocalMean`, `PierceSmooth`, `PierceAbel`, `PierceLines`, `PierceLineBounds`, `PierceSieve` | The finite period, Möbius inversion, the norm of the mean over one period, the tilted divisor sum, partial summation and the sum of the progression errors over the units. |
| (4.5)–(4.7) | `PierceSlots`, `PierceShare`, `PierceAdmit`, `PierceReindex`, `PierceUnitSum`, `PierceIdeal` | The normalized sieve with rate exp(−0.00017T), the exact denominator and conductor conditions, the unit permutation, and the error of each block. |
| (4.6)–(4.7) | `PierceRestrict`, `PierceMatrix`, `PierceModel`, `PierceBinError`, `PierceReject`, `Slot.low_error` | The full low-step error with factor uₕ exp(−ξT/200), including the cost of deleting irregular digits. `sieve_eventually` supplies the hypotheses at every scale T ≥ (log N)^(1/25) for sufficiently large N. |
| (4.5) | `PierceNormalization`, `symbol_trivial` | The sieve scalar is exactly one for the trivial weight at every admissible block. |
| (4.6) to (4.8) | `PierceLow.lean`, `local_sum_bound`, `ramanujan`, `amplitude_phased`, `ideal_contraction` | Ideal low-conductor iteration for bounded input coordinates, with a primitive root at each conductor and multipliers of modulus at most one that may depend on both conductors at every step. Includes the centered case. |
| After (4.8) | `PierceRefined.lean`, `majorants`, `refined_ideal` | Sharper bound using B(d), with a bound on the sum of squared coordinates on each contributing set for step two. The later steps use a uniform bound on individual inputs. |
| (4.8)–(4.9) | `PierceSignal`, `PierceIdealRun`, `PierceMajor`, `PierceMajorPrimes`, `PierceProfile`, `PierceProduct` | Ideal contraction for the low matrices. The divisor profiles include two extra steps, with norm cost at most T^4.51. |
| (4.8)–(4.9) | `PiercePristine`, `PiercePerturb`, `PierceAggregate`, `PierceEdges`, `PierceWindow`, `PierceMove`, `PierceFrame`, `PierceLowRun` | Bounds after arbitrary further ideal steps are preserved by the actual transitions. Removed factors move probability between divisors independently of the cutoff. |
| (4.9) | `PierceNarrow`, `PierceExit`, `PiercePeak`, `PierceLayer`, `PiercePrepare`, `PierceDeparture` | Counting multiples of hg, separate maxima over cutoffs, the low component and its defect, and up to two further steps. |
| (4.9) | `PierceSharpLayer`, `PierceSharpExit`, `Window.leave_low` | The sharper T^(9/2+ε) estimate for each ε > 0, using the maximum Fourier coordinate from the third step. |
| (4.10), (4.11), (4.14) | `PierceDiagonalSum`, `Window.diagonal_sum`, `Window.diagonal_bound`, `Window.two_plus` | The diagonal identity includes all digits below the cutoff. The error estimate retains the factor 1/h. The two-step bound adds exp(−0.0005 T) times a weighted sum of input norms to the diagonal term. |
| (4.10) | `PierceDigits.lean`, `equal_digit` | Pair of classes after the same digit with a shared uniform residue on 1 through n. |
| (4.12) to (4.15) | `PierceEnding.lean`, `Ending.iteration`, `Ending.cap_bound`, `Ending.sum_ending` | Iterates an assumed one-step norm inequality for real coefficients. The final cutoff can depend on the output divisor. |
| (4.15) | `PierceDigits.lean`, `digitWeight_half`, `average_test`, `digitEnding_cost`, `ordered_tail` | Specializes the iteration to the digit weights, denominators, divisor tests and the exact harmonic factors. |
| (4.10)–(4.15) | `PierceOrdered.lean`, `equal_digit_complex`, `diagonal_complex`, `diagonal_error`, `Bounds.step`, `Bounds.decay` | Complex overlap, the diagonal error with its 1/h weight, and iteration from the component bounds through the final geometric estimate. |
| (4.12)–(4.14) | `PierceSplitRun`, `PiercePaths`, `PierceConditions`, `PierceOffDiag`, `PierceSelected`, `PierceBlend`, `PierceRange`, `PierceEqual`, `PierceGap` | The actual two-step families, off-diagonal estimate, common projection, and the recurrence including the missing diagonal term. |
| (4.12)–(4.13) | `PierceSharpCost`, `PierceSharpRecurrence`, `Window.one_step` | A common family of errors for all real coefficients and cutoffs. The exponential rate is ξ/1000 and the power 9/2+ε holds for each fixed ε > 0 by `lowCost_bound`. |
| (4.15) | `PierceWholeEnding`, `Window.whole_ending` | The actual ordered run, starting from any stage at least three. The maxima may occur at different cutoffs. |
| Proposition 4.1 | `PierceUniformScale`, `PierceProposition`, `order_uniform`, `ordered_estimates` | The estimates are uniform for all sufficiently large T and (log N)^(1/25) ≤ T with 0 < ξ ≤ 10^(−15). |
| Proof of Proposition 4.1 | `PierceSharpIteration`, `PierceSharpPowers`, `PierceSharpOrdered` | The powers 5+ε and 5.56+ε for every fixed ε > 0 before rounding to 5.06 and 5.59. |
| Proposition 4.1 | `PierceExpel`, `PierceTotalFee`, `PierceIterate`, `PierceRunCost`, `PiercePointRun` | `Window.general_run` and `Window.point_run` with costs exp(100 ξ T) and T^5.06. `Window.restart_run` uses the explicit hypotheses `Start` and `hi` on the centered input and its first five norms. |
| Section 4 | `PierceBundle`, `PierceGates`, `PiercePaint`, `PierceSparse`, `PierceLastWord`, `PierceExactRun` | Composition of word sums with denominator tests. `Window.frame_value` identifies the actual ordered recurrence with the sum on a fixed count. |
| Proposition 4.1 | `PiercePositive`, `PierceCenter`, `PierceSeed`, `PierceJoined`, `PierceJointCost`, `PierceBegin`, `PierceRestart` | `Window.centered_batch` proves the centered estimate with factor T^5.59 after the preceding word sum. |
| Section 6.3 | `PierceDifference`, `PierceTotals`, `PierceJunction`, `PierceFinishPair` | `centered_identity` identifies the phase sums exactly. `finish_pair` recovers the two histograms, including the count tests. |
| Sections 4 and 6.3 | `PierceTiling`, `PierceMesh`, `PierceTileCells`, `PierceClean`, `PierceBadDigits`, `PierceMulti`, `PierceRare`, `PierceCleanLoss` | Existence of a subdivision respecting cell phases, the exponential moment on exceptional bins and the cost of excluding every such bin on one scale. |
| Section 6.3 | `PierceLater`, `PierceLaterEst`, `later_est` | The later comparisons with rate exp(−0.033 W) and the uniform real loss for all entering denominators dividing N. |
| Lemma 5.1 | `PierceRanks`, `PierceTokens`, `PierceForward`, `PierceLift`, `PierceBackward` | The reciprocal rank bound, the progression with its first term, the induction at the threshold max(previous digit + 1, current divisor), and the reverse estimate at each output. |
| Lemma 5.1 | `PiercePeriods`, `PierceInitialNorm`, `PierceEarly`, `initial_norm` | The full norm bound with C₁ = 2, for any subset of words of a fixed length with bounded divisor product, and complex coefficients bounded in absolute value by the real word law. A finite common period gives the exact Gram form. |
| Lemma 5.1 | `PierceInitial.lean`, `competitor`, `initial_progression`, `same_progression`, `initial_divides` | Integer lifts of the reverse choices, the unit coefficient and the single progression for the preceding digit, and pairwise coprimality of the recovered factors whose product divides the initial numerator. |
| Section 6.3 | `PierceBinCut`, `PierceScore`, `PierceOrdinary`, `PierceTolls` | Counting the digits in exceptional bins, concatenation at the actual denominator and exponential moments. |
| Section 6.3 | `PierceCargo`, `PiercePartition`, `PierceEarliest`, `PierceCutCounts`, `PierceSaving`, `PierceOneRange` | `Tiling.control` proves the norm estimate on one scale by splitting at the first exceptional bin. The leading regular run has a prescribed count. |
| Section 6.3 | `PierceTauMean`, `PierceSeedCost`, `PierceExtendCost`, `PierceHead`, `PierceMultiscale` | `Head.full_prefix` supplies the cost on all scales with a uniform exponential moment and a norm bound for every budget. |
| (6.4)–(6.5) | `PierceLocalRates`, `Head.first_norm`, `comparison_norms` | The first and later residue norms have rates exp(−0.001 t) and exp(−0.033 W), with a separate bound on the discarded probability. |
| Section 6.3 | `PierceFirstGroup`, `PierceFirst`, `initial_estimate` | Centering at the first junction and the residue comparison with the exceptional mass and histogram loss included. |
| Theorems 1.1 and 1.2 | `PierceTheorems`, `main`, `comparison`, `uniform_mean`, `coprime_mean` | Unconditional statements for all sufficiently large denominators. |
| (6.7) | `PierceSampling.lean`, `progression`, `overlap_discrepancy`, `sampling` | A discrepancy of at most one for a progression, followed by the signed second-moment estimate for real coefficients, with the residue energy defined as a double sum of overlaps. |
| After (6.7) | `PierceTransfer.lean`, `sample_abs`, `sample_records` | Absolute error on open grids with varying denominators and moduli. Each record has its own index set. The bound on the total mass of the coefficients and the upper bounds on the moduli are hypotheses. |
| Section 6.4 | `PierceTransfer.lean`, `Transfer.contraction`, `Transfer.mixing`, `Transfer.accumulate`, `Transfer.restore` | Unweighted finite laws on states with possible discards, prefix weights with sum at most one, sum of replacement errors and restoration of omitted mass. See `PierceRun` for the actual complex-weighted transitions. |

The modules from `PierceWords` onwards use the namespace `PierceResidues.Paper`.
The function `len` counts divisions including the last, `cut` returns the actual
digit list below the cutoff and the next remainder, and `digits` forgets
the order of this strictly increasing list. The uniform means `Q` and
`Qcoprime` use the same recurrence and sets of numerators as the October
project. The proof of `short_tail` takes X = ⌈exp(L/(4j))⌉. Since X^(j+1)
≤ N, each extra grid point in the closed cover is absorbed into the main
term for that word.

The small-cutoff proof in `PierceDirect` retains words of size at most
L/(2 log X). A lower bound for each open-word probability suffices after
shifting each test into [0,2]. To bound the subgrid cost, `PierceDivisors`
uses two divisor convolutions. For H = ∑_{d∣N} 1/d, the cost of Section 6.5
is at most H⁶. In `PierceHarmonic`, under the probability proportional
to 1/d the mean of log d is at most 2 log log N + 1 by the von Mangoldt
identity. At least half the mass is below exp(4 log log N + 2), which
gives H ≤ 6 + 8 log log N by comparison with a harmonic sum.

`Cell.den` is the current denominator, `Cell.modulus` the period of the
normalized class and `Cell.phase` its integer residue. A class is evaluated at
the rational grid point `k/n` by testing `k ≡ n * phase (mod modulus)`.
As in Section 2, a common multiple of the periods suffices for each calculation.

In Lemma 3.1, `Alphabet` takes a finite set of distinct reduced digits
coprime to the input conductor. The parameters Z, K, P, A and W bound
the digit, the exponent in Z ≤ 2^K, the small-prime threshold, the
number of larger prime factors with multiplicity, and the absolute
weight. The product multiplicity is bounded by (K+1)^(rP) r^(rA).
The threshold and moment orders are parameters. `energy` is the mean
square over the unit group. The code bounds the energy of each
projected character by g/φ(g)² using additive Parseval. The compression
bound follows by Cauchy–Schwarz and the row and column sums.
`blocks_counting` restores counting measure on the units and the
factor 1/(g₁g₂) for squared norms.

The two proofs of the phase identity are complementary.
`Fourier.unit_pull` uses the reduction kernels and Möbius inversion.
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
the diagonal written as a weighted root mean square. It is a parameter
of this finite result. The applications below prove the inequality for
the actual ordered operators using the Fourier estimates.
Here `Y a` is the left boundary of the bin of digit a. In the application
to (4.10) the test `keepFactor` checks only h ≤ H. Each digit excluded by
(3.1) would contribute a whole nonnegative square to the diagonal, so
including it is harmless. Digit zero has weight zero.
The finitely many relevant cutoffs can be extended to every natural
number by setting the norm to zero off the set of cutoffs and `keep`
to false for all unavailable digits. The real coefficients suffice
because the iteration begins with one output indicator and pulls it
back by multiplication by divisibility indicators.

In `PierceOrdered.lean`, read the fields of `Bounds` before
`Bounds.decay`. The fields `different`, `equal` and `missing` assume
a bound for pairs of distinct final digits, domination of the projected
diagonal and an estimate for the omitted terms. The theorem also
requires the aggregate error estimate `hV`, initial bounds and
256 H E ≤ 1. Here H bounds √(2 H_C U_r) and E is an error coefficient.
In `PierceIterate` and `PierceTotalFee`, `upper_order` and `iter_price`
supply these estimates for the actual ordered operators. `Window`
allows disjoint bins with gaps and uses only complete bins at each
cutoff. In `frame`, the initial multiple is A/R on [A,C] and zero
elsewhere. At a bin boundary this is the paper’s recurrence.

## Scope

The reduction to `LocalEstimates` in `PierceCombine` is intermediate.
`first_est` and `later_est` establish the two estimates, and
`local_of_initial` joins them. The proof of `comparison` uses this chain
through `comparison_of_initial`. The proof of `main` then applies
`main_of_comparison`. Both the arithmetic and analytic steps needed
for the main theorems are included. The proofs of the further consequences
in Section 1 import those theorems. For the normal limit, `empirical_char`
computes the characteristic function of the grid distribution and
`normal_limit` uses Lévy's continuity theorem in Mathlib. For the
coupling, `misses` includes unequal records and a large discrepancy at
any of the cutoffs. The proofs use finite sums for this joint law.

Lean checks the mathematical statements in the source files. Comparing
definitions with the intended problem, checking the exposition and
assessing the literature and novelty remain tasks for human review.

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
- `test_uniform_initial.py` enumerates reverse ranks and auxiliary divisors,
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
