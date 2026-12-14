# Reproducing the research notes

Run commands from the repository root. The [publication build](../PUBLICATION.md#reproduction)
checks the main paper's [grid calculation](../code/uniform_mean.py) against
the [reference data](../data/uniform_mean.json). The [October archive](october/README.md#reproducing)
has separate build instructions.

## Research PDFs

The three documents in [drafts/](drafts/) use pdfLaTeX. Build from that
directory so that nested inputs resolve. The following command replaces
the three draft PDFs.

```sh
(cd research/drafts && export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 &&
  for file in average-length mean-lower-bound research; do
    for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$file.tex" || exit 1; done
  done)
```

### Where to edit

| Document | Sections shared with the notebook |
| --- | --- |
| [Extended draft](drafts/mean-lower-bound.tex) | Sections 7–18 are notebook sections 16–27. Both proofs of the lower bound also use the subsections on [removing factors](drafts/sections/removing-factors.tex) and [their cost](drafts/sections/factor-cost.tex). |
| [Average maximum length](drafts/average-length.tex) | The two sections on [averages](drafts/sections/average.tex) and [sparse grids](drafts/sections/sparse.tex) are notebook sections 28–29. |

Edit these results once in [sections/](drafts/sections/) and rebuild both
documents that include them. The earlier Fourier estimates in the extended
draft and the [notebook](drafts/research.tex) differ in their digit weights
and bin widths. The main paper has its own standalone source.

## Test suite

The tests use Python 3 and a C compiler. They do not require the large
enumerations below.

```sh
python3 -m unittest discover -s code -p 'test_*.py'
```

## Regenerating data

The following commands overwrite files in [data/](../data/). Run only the
groups you need. Some enumerations take several minutes or require 8–10 GiB
of memory. The optional short-length counter uses SymPy. The samplers for
highly divisible denominators support python-flint for faster arithmetic.

Create the output directory for the C programs first.

```sh
mkdir -p build
```

### Earlier lower bounds and averaging over denominators

```sh
python3 code/reverse_coding.py > data/reverse_coding.json
python3 code/weighted_reverse.py > data/weighted_reverse.json
python3 code/group_count.py > data/group_count.json
python3 code/iteration.py > data/iteration.json
python3 code/windows.py > data/windows.json
python3 code/typical_windows.py > data/typical_windows.json
python3 code/universal.py > data/universal.json
python3 code/ancestry.py > data/ancestry.json
python3 code/average.py > data/average.json
python3 code/sparse_grids.py > data/sparse_grids.json
```

### Highly divisible denominators and product cutoffs

```sh
python3 code/tuned.py > data/tuned.json
python3 code/tuned_samples.py > data/tuned_samples.json
python3 code/gain_counts.py > data/gain_counts.json
python3 code/uncapped.py > data/uncapped.json
python3 code/remaining.py > data/remaining.json
python3 code/spacing.py > data/spacing.json
python3 code/multiples.py > data/multiples.json
python3 code/reciprocals.py > data/reciprocals.json
python3 code/dual.py > data/dual.json
python3 code/descent.py > data/descent.json
python3 code/records.py > data/records.json
```

### Dyadic bands and visit probabilities

```sh
python3 code/initial_process.py > data/initial_process.json
python3 code/quantitative.py > data/quantitative.json
python3 code/full_reset.py > data/full_reset.json
python3 code/all_primes.py > data/all_primes.json
python3 code/stopped_record.py > data/stopped_record.json
python3 code/residue_l1.py > data/residue_l1.json
python3 code/grid_profile.py > data/grid_profile.json
python3 code/merger_extremes.py > data/merger_extremes.json
cc -O3 -Wall -Wextra -Werror code/occupation.c -o build/occupation
build/occupation 27 > data/occupation.csv
python3 code/occupation_limit.py 20 > data/occupation_limit.csv
python3 code/occupation_limit.py 5 --exact > data/occupation_limit_exact.csv
python3 code/occupation_mod_three.py 18 > data/occupation_mod_three_limit.csv
build/occupation 27 --mod-three > data/occupation_mod_three.csv
python3 code/band_sample.py > data/band_sample.csv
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
```

### Dyadic enumeration, sampling and doubling

```sh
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
python3 code/mean_residuals.py > data/mean_residuals.csv
```

The doubling experiment enumerates each chosen denominator exactly.
The `random` option chooses the denominators. Paired sampling identified
the [55 further cases](../data/selected_doubling.csv). The example above
checks the first case. To verify all 55, run

```sh
tail -n +2 data/selected_doubling.csv | cut -d, -f1 | xargs build/selected_doubling > build/selected_doubling.csv
diff -u data/selected_doubling.csv build/selected_doubling.csv
```

With SymPy installed, the [short-length counter](../code/short_counts.py)
works beyond the range of full enumeration.

```sh
python3 code/short_counts.py 64 > data/short_counts.csv
```

The counter uses the reverse divisor graph and checked integer factorizations
to count odd numerators of lengths two and three. This verifies cap four
through $2^{63}$ while leaving the full mean unknown. The test suite uses
trial division and forward enumeration for its independent checks.

### Drift and the continuous clock

```sh
python3 code/metric_clock.py --counterexample > data/metric_clock_counterexample.json
python3 code/clock_moments.py 20 > data/clock_moments.csv
python3 code/clock_drift.py > data/clock_drift_moments.csv
python3 code/clock_drift.py --sample > data/clock_drift_sample.csv
cc -O3 -Wall -Wextra -Werror code/full_drift_square.c -o build/full_drift_square
build/full_drift_square > data/full_drift_square.csv
python3 code/prefix_drift_period.py > data/prefix_drift_period.json
python3 code/valuation_drift.py --exact > data/valuation_drift_exact.csv
python3 code/valuation_drift.py --constant > data/valuation_drift_constant.json
python3 code/valuation_drift.py > data/valuation_drift_sample.csv
python3 code/stopped_drift.py > data/stopped_drift_sample.csv
python3 code/stopped_drift.py --counterexample > data/shifted_grid_counterexample.json
python3 code/shifted_caps.py > data/shifted_cap_certificates.json
cc -O3 -Wall -Wextra -Werror code/clock_comparison.c -lm -o build/clock_comparison
build/clock_comparison 25 > data/clock_comparison.csv
```

### Entry blocks and terminal quotients

```sh
python3 code/dyadic_hankel.py > data/dyadic_hankel.json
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
python3 code/block_first_tail.py > data/block_metric_counterexample.json
cc -O3 -Wall -Wextra -Werror code/verify_block_first_tail.c -o build/verify_block_first_tail
build/verify_block_first_tail
```

The ancestor polynomials have finite degree, so the exact integer calculation
covers all original exponents at each remaining level through 12. Level 12
takes several minutes. The test suite uses smaller cases. The following
independent check enumerates the ancestors directly, about 79 million at
level 11.

```sh
PYTHONPATH=code python3 - <<'PY_CHECK'
from level_blocks import AncestorPolynomials
from test_level_blocks import direct_forest
for level in range(2, 12):
    engine = AncestorPolynomials((1 << level)//3)
    assert engine.entrance_law(level) == direct_forest(level)
PY_CHECK
```
