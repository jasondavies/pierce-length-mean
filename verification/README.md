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
| (5.6) | `PierceSampling.lean`, `progression`, `overlap_discrepancy`, `sampling` | A discrepancy of at most one for a progression, followed by the signed second-moment estimate for real coefficients, with the residue energy defined as a double sum of overlaps. |

`Cell.den` is the current denominator, `Cell.modulus` the period of the
normalized class and `Cell.phase` its integer residue. A class is evaluated at
the rational grid point `k/n` by testing `k ≡ n * phase (mod modulus)`.
There is no need to construct the full product of the p-adic integers in Lean.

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
  propagation through a junction, independent word probabilities, cutoffs
  with equality, and cumulative gcd restrictions.
- `uniform_mean.py` reports ten exact calculations. `cutoffs` gives the cell
  boundaries. `joins` lists their indices at the successive interval ends,
  including the start. `cap` bounds the cumulative gcd. Each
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
