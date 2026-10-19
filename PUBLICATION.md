# Publication review and Palomar preparation

Reviewed on October 19, 2026, starting from commit
`8c631c0` (the project rename). This is an automated repository review, not
independent human peer review or a certification of novelty.

The review found no defect in the stated lower-tail theorem, the two mean
bounds, the occupancy estimates, or the gcd and expansion identities. The
publication changes clarify three points in the exposition and prepare an
independent statement surface for Palomar. Publication and registration have
not been performed.

## Findings addressed

1. **Digit products after termination.** The counting proof uses `Q_d` for
   rational expansions that may terminate before depth `d`. The paper now
   explicitly keeps the product constant after termination. This does not
   change its integrals, since the rationals form a null set.
2. **Restriction to subsets.** The exceptional-set bound remains an absolute
   bound after restricting the numerators. A mean bound for the subset also
   needs the exceptional set to be negligible relative to that subset.
   The paper now states this condition; the coprime mean satisfies it.
3. **Comparison with Mangerel.** Appendix A's first moment counts chains
   reaching an open remainder interval after a nonempty prefix. It is a
   subcount of full digit occupancy, not literally the identical quantity.
   The paper now explains the initial-digit and terminating-endpoint cases,
   and states the comparison as a sharper bound on that subcount.
4. **Palomar interface.** The repository previously lacked an independent
   Challenge/Solution pair, Comparator configuration, submission metadata,
   and CI. Those are now included. Every Lean source uses the module system.
   The paper and README distinguish Challenge's deliberate proof holes from
   the completed proof development.

## Evidence and scope

| Check | Result |
|---|---|
| Lean v4.35.0 / pinned Mathlib build | Passed, including Challenge, Solution, and Axioms |
| Axiom audit | All twelve submitted results use only `propext`, `Classical.choice`, and/or `Quot.sound` |
| Sandboxed Comparator | All twelve accepted by Lean, NanoDa, and con-ron; con-ron checked 20,302 declarations |
| Independent Challenge | Mathlib-only import; full definitions; twelve intentional theorem holes; below 300 lines and 32 KiB |
| Palomar local contracts | Metadata, source modules, configuration, nine dependency pins, and supported toolchain passed |
| Root license | `LICENSE` is the canonical Apache-2.0 text up to whitespace and matches the metadata |
| Numerical regression suite | All ten tests passed |
| Exact mathematical checks | 20,100 orbits, 16,000 counting inequalities, and 50,800 cylinder counts passed |
| Table 1 | All ten rows and standard errors reproduced; underlying stored means checked |
| Other comparison data | All 28 stored comparison rows checked, including the unselected final lcm row |
| Table 2 | Entire nine-row model-failure dataset reproduced, including certified trial-division factorizations and the exact mean |
| Superior highly composite model | All five stored model-only rows reproduced |
| Exhaustive C results | All six stored denominator runs reproduced; strict compiler warnings and undefined-behavior sanitizer passed |
| Bibliography and PDF links | All fourteen entries cited; no missing citation keys; all fourteen DOI targets present in the PDF |

The build reports the twelve expected Challenge proof-hole warnings and existing
unused-variable linter warnings. The original proof bodies are unchanged by the
module-system migration. The rebuilt PDF has no LaTeX warnings.

The statement review checked quantifier order and uniformity in the denominator,
the inclusive numerator range `1 ≤ b ≤ a`, the coprime averaging denominator,
the occupancy range and explicit constants, and the finite expansion's
normalization. The proof review followed the integer cylinder bounds,
first-crossing decomposition, Rankin bound, potential estimates, final
asymptotic argument, and gcd telescoping identity. The paper's real-variable
proof and the finite-sum Lean replacement are described separately in Section 7.

The rounded data have a maximum absolute truth/model difference of 1.65,
and maximum relative differences of 5.602% for `log(a) ≥ 20` and 1.636% for
`log(a) ≥ 100`. These support the paper's empirical summaries, not the
asymptotic conjecture. The code's samples exclude `b = a`; the formal average
includes that single numerator, whose length is one. The exact mean in the
last model-failure row includes it.

The literature check revisited the stated mean bound, the cited metric facts,
and Mangerel's first moment. The later
[Baraskar–Vukusic preprint](https://arxiv.org/abs/2508.20853) concerns sets of
remainders at fixed iteration depths; it does not state an improved mean-length
bound. This search is not an exhaustive novelty determination.

## Reproduce the checks

From a normal checkout with dependencies inside its own `.lake/packages`:

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env lean Axioms.lean
bash scripts/verify-comparator.sh
python3 -m unittest discover -s code -p 'test_*.py'
python3 scripts/check-math.py
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error pierce-length-mean.tex &&
  pdflatex -interaction=nonstopmode -halt-on-error pierce-length-mean.tex)
```

Python needs only its standard library. The C tests require GCC. PDF generation
requires pdfLaTeX, Latin Modern, and the packages named in the paper's preamble.
Comparator requires Linux and working bubblewrap user namespaces. The checked-in
script uses the independent kernels bundled with the pinned Lean toolchain.

The development checkout uses shared dependency symlinks outside this project.
Comparator hides those external workspaces. For this review it ran in a
self-contained temporary copy with all nine dependencies at their manifest
revisions and clean tracked sources. Bubblewrap ran with its sandbox enabled;
the outer development sandbox's namespace restriction required an elevated
invocation. Neither the dependency symlinks nor any build output is submitted.

To regenerate and compare all numerical data without overwriting the originals:

```sh
set -eu
repro_dir=$(mktemp -d)
for family in primes pow2 lcm hcn tuned shcn_model; do
  python3 code/pierce_length_mean.py "$family" > "$repro_dir/$family.txt"
  diff -u "data/$family.txt" "$repro_dir/$family.txt"
done
python3 code/table_se.py > "$repro_dir/table_se.txt"
diff -u data/table_se.txt "$repro_dir/table_se.txt"
python3 code/model_failures.py > "$repro_dir/model_failures.txt"
diff -u data/model_failures.txt "$repro_dir/model_failures.txt"
python3 code/fixed_a_inequality_check.py > "$repro_dir/fixed_a_inequality_check.txt"
diff -u data/fixed_a_inequality_check.txt "$repro_dir/fixed_a_inequality_check.txt"
```

The tuned runs take several minutes. The regression suite reproduces
`data/fixed_a_1e6.txt`, so a separate C-data command is unnecessary.

The workflow in `.github/workflows/ci.yml` runs the faster checks on each push
and pull request. It uses immutable action and validator revisions. It has not
yet run on GitHub because this repository has not been published. Full numerical
reproduction is a local release check rather than a per-push CI task.

## Palomar handoff

The setup follows the [submission instructions](https://palomar-registry.org/how-to-submit)
and [binding submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
The local validator revision is
`PalomarRegistry/PalomarSubmission@d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44`;
helper scripts come from
`PalomarRegistry/PalomarTemplate@2891de4c48955af824969a263d31b25e7a9a1406`.

The project lives at the repository root. Use the conventional paths:

| Submission setting | Value |
|---|---|
| Public GitHub repository | To be created by the maintainer |
| Commit | Full 40-character SHA after committing and pushing these changes |
| Project path | Leave blank (repository root) |
| Comparator config path | Leave blank (`comparator.json`) |
| Metadata path | Leave blank (`formalization.yaml`) |
| Responsible author and maintainer | Jason Davies |
| Scope | Twelve declarations listed in `comparator.json`; no random-model conjecture |

Remaining steps:

1. Review the mathematical statements and the authorship, AI-use, and review
   disclosures in `formalization.yaml`; the existing paper records author
   self-review, but this pass does not constitute independent human review.
2. Commit the prepared files, create a public GitHub repository, push the exact
   snapshot, and check CI. Record the full result of `git rev-parse HEAD`.
3. Submit that public snapshot through Palomar, complete its authorization
   process, and retain the status-page link. Palomar's full mechanical and
   editorial checks remain outstanding; the local checks do not certify that
   those will pass. Registration is a later explicit decision by the maintainer.

Palomar's license detector could not be installed in this development environment
because Ruby development headers are absent. The canonical-text comparison above
passed; the registry's own license detection remains part of its full verification.
The registry will also perform its complete import-closure, source-integrity,
and public-snapshot checks. No submission or registration request has been sent.
