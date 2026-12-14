> **October 2026 archive.** For the current manuscript and proof checks see [the review guide](../../PUBLICATION.md).

# Publication review and Palomar preparation

## October 22, 2026: stronger occupancy and a distribution draft

The main manuscript now acknowledges Ahn's October 19 preprint
[arXiv:2610.26594](https://arxiv.org/abs/2610.26594), which matches the leading
mean and lower-tail results and provides quantitative and discrepancy extensions.
The historical novelty assessment below predates this comparison.

The occupancy range is now `r ≤ exp(0.6 sqrt(log a))`, with the same relative-error
rate `exp(-sqrt(log a)/2)`. The explicit constant is 6 for `a ≥ exp(4096)`.
The old range 0.4, constant `2 + 4 exp(3)`, and threshold `exp(13)` are retained
as `occupancy_explicit`; the wider bound is `occupancy_wide_explicit`.

The updated thirteen Challenge/Solution declarations passed Comparator's statement
and axiom checks and sandboxed Lean, NanoDa, and con-ron kernel replays.
Con-ron accepted 20,298 declarations. Exports were freshly generated from this
workspace, including the primitive targets from the pinned toolchain; the
`--challenge-from-export` and `--solution-from-export` path avoided the workspace's
dependency symlink. Exporting and building used the normal workspace; the kernel
replays used bubblewrap. The initial restricted run could not create a network
namespace; the permitted rerun completed successfully.

`research/october/digit-law-transition.tex` and its PDF contain a separate research draft:
an approximation for the entire truncated digit law, a sharp total-variation
transition at `log R = sqrt(2 log a)`, its Gaussian critical profile, and a central
limit theorem for the number of digits below the cutoff. These have written
proofs. `PierceLengthMean/Information.lean` verifies the general finite probability
inequalities used in that proof, with only standard axioms. It does **not**
formalize the application to Pierce pattern intervals or the Gaussian limit.
The three information lemmas are axiom-audited but are not in the thirteen
Comparator targets.

New exact tests passed 204,600 pattern-atom discrepancies and 5,000 information
bounds. Exhaustive comparisons for denominators 1,000, 10,000, and 100,000 are
in `data/digit_law.csv`; the Gaussian values and their analytic error bounds are
evaluated in floating point, while total variation is computed exactly before
decimal printing. The existing ten numerical regression tests and all existing
exact mathematical checks passed. The Lean build and both PDFs build cleanly
apart from the thirteen intentional Challenge proof-hole warnings.

Searches for Pierce joint digit distributions, total variation, independence on
fixed-denominator rational grids, and entropy did not locate the same transition
result. Shallit's real-variable independence law, Ahn's October mean-bound paper,
and the non-identically-distributed Berry--Esseen inequality in Tyurin's Theorem 7
were checked for the relevant inputs. This is a preliminary novelty assessment,
not a claim of exhaustive coverage. The new draft requires independent mathematical
review, further novelty review, and author review before submission.

## October 19 review record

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
| Sandboxed Comparator | All twelve accepted by Lean, NanoDa, and con-ron; con-ron checked 20,295 declarations at the final review tip |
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
| Bibliography and PDF links | The original fourteen entries passed; the follow-up audit below expands this to twenty-one cited entries, eighteen with verified DOIs |

The build reports only the twelve expected Challenge proof-hole warnings. The
original proof bodies are unchanged by the module-system migration. The rebuilt
PDF has no LaTeX warnings.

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

## Second review pass

A second full review on October 19, 2026 (Claude Code), in two rounds on the
`review-fixes` branch, again found no error in any proof or formal statement.
It changed the following.

- **Paper.** Qualified the abstract's claims about the tuned family and the
  Table 2 primes. Made the `o(ln a)` consequence conditional on the model
  heuristic. Stated the conjecture's families precisely. Explained the model's
  first step and the rounding convention, and added the fixed-modulus caveat for
  Table 2. Reduced notation clashes (`ℙ` for Lebesgue measure). Added
  Erdős–Shallit's Theorem 6 and the journal version of Baraskar–Vukusic.
  Corrected several wordings and line breaks. Updated the date.
- **Lean.** `gcd_step` and `stop_iff` no longer take the unused hypothesis
  `rem a b i ≠ 0`; they hold at every index, and Challenge.lean matches.
  Removed duplicate and dead internal lemmas and unused internal hypotheses,
  applied Mathlib style fixes, and wrapped lines to 100 characters. Brought
  [BLUEPRINT.md](BLUEPRINT.md) up to date. No public statement other than those two changed.
- **Repository.** Pinned CI to `ubuntu-24.04` and push builds to `main`;
  replaced `assert`-based checks; corrected timings, the Comparator path below,
  and the numerical-code docstrings; made the PDF build reproducible.

The Lean build, axiom audit, and sandboxed Comparator check in the table above
were rerun on the final tip of that branch.

## Follow-up literature and DOI audit

Checked on October 19, 2026, from commit `3640333`. The search covered
finite Pierce lengths, mean and maximum length, alternating Engel expansions,
first Ostrogradsky expansions, digit products, metric deviations, and iterated
remainder sets. It followed references from Shallit, Erdős–Shallit,
Chase–Pandey, Mangerel, and recent papers, and checked author and institutional
pages for later versions. Primary texts were inspected for the specific claims
below. This is a literature search, not an exhaustive novelty determination.

Seven references have been added at the points where they are relevant:

| Source | Finding and treatment |
|---|---|
| [Kešelj (1996), CS-96-21](https://cs.uwaterloo.ca/research/tr/1996/21/cs-96-21.pdf) | Theorems 2–3, printed pp. 15 and 18, give a logarithmically refined cubic-root upper bound and a uniform maximum-length lower bound of order `log(a)/log(log(a))`. The latter predates Chase–Pandey's Theorem 1.2. Corrected the introduction's attribution; the report also contains numerical work. |
| [Quas (2014), MathOverflow answer](https://mathoverflow.net/a/164184) | Earlier heuristic replacing the next remainder by `floor(U m)`. Credited at the start of the random-model section; the paper adds gcd gains and exponent depletion. |
| [Fang (2015)](https://doi.org/10.1016/j.jnt.2015.04.008) | Metric large and moderate deviations for alternating Engel expansions. Added context beside the digit-growth discussion, distinguishing the real-variable setting from the fixed-denominator counting problem. The publisher abstract and bibliographic record were available; the full article was not accessible in this audit, so no detailed theorem equivalence is claimed. |
| [Ahn (2023)](https://doi.org/10.4171/JFG/142) | Lemma 4.8 counts increasing strings of fixed length with bounded product. Cited beside the all-length Rankin count; it is related prior work, not a claimed source for the identical estimate. The paper also confirms the alternating-Engel terminology. |
| [Baraskar–Vukusic (2026)](https://cs.uwaterloo.ca/journals/JIS/VOL29/Vukusic/vukusic2.html) | Studies sets of distinct iterated remainders, including their relation to Pierce length. Added to the introduction. Now published in J. Integer Seq. 29 (2026), Article 26.1.4, which has no DOI; the paper cites the journal version and keeps the arXiv DOI. |
| [Baraskar–Gokhale–Jain–Kieżun (2026)](https://doi.org/10.48550/arXiv.2609.24412) | Proves nonconvergence of normalized remainder-set sizes at each fixed depth at least two. Added the September 2026 follow-up and explained that these sets discard starting-point multiplicities. |
| [Shallit's talks page](https://cs.uwaterloo.ca/~shallit/talks.html) | Reports an unpublished `n^(3/10)` upper bound, attributed there to an LLM. Included explicitly as an unpublished report, without implying a published proof or DOI. The maintainer confirmed this is separate from his ongoing `pierce-length-bound` work. |

Shallit's Theorem 16 now directly supports the almost-sure digit-growth law in
the square-root-scale remark. The earlier citations to his Theorems 1, 2, 14
and 15 were checked against the original text. Erdős–Shallit's Theorem 7 and
the expectation on p. 44, Chase–Pandey's Theorems 1.1–1.2, and Mangerel's
Appendix A were rechecked. The distinction between Mangerel's nonempty-prefix,
open-interval count and full digit occupancy remains explicit. The Palomar
metadata now records Kešelj's earlier result as well.

All **eighteen DOI records** in the revised bibliography were retrieved from
Crossref (fourteen journal, proceedings, or book records) or DataCite (four
arXiv records) and matched to the cited works. Existing DOI identifiers were
correct. Published records are used for Ahn and Fang, and the second review
pass found the journal version of Baraskar–Vukusic, which is now cited alongside
its arXiv DOI. The other three arXiv works retain explicitly labelled preprint
citations because no journal version was identified. Moschovakis remains dated 2019, matching the book's copyright and
first-publication statement and the author's copy, despite Crossref's 2018
online/print date fields.

The three references without DOIs are the Kešelj technical report, the Quas
answer, and Shallit's web updates. The report's author/institutional listings
and a Crossref title/author search yielded no matching DOI. The web references
have direct URLs and access dates. No identifier was guessed or substituted
from an unrelated record. All twenty-one bibliography entries are cited, and
the rebuilt PDF contains all eighteen DOI targets with no undefined citations.

The broader search also considered the following adjacent directions:

- [Viader–Bibiloni–Paradís (1999)](https://doi.org/10.4064/aa-91-2-107-115):
  metric digit-gap restrictions for Engel and Pierce expansions.
- [Ahn's Hausdorff-dimension work](https://arxiv.org/abs/2304.14162):
  exceptional real-digit growth sets.
- [Lu–Long–Shang (2026)](https://doi.org/10.1016/j.jmaa.2025.130019):
  limit laws and fractal properties for digit gaps (publisher abstract checked).
- [Ahn's September 2026 leap-year preprint](https://arxiv.org/abs/2609.30919)
  and [his October 2026 category-transfer preprint](https://arxiv.org/abs/2610.00946):
  digit-product fluctuations and topological transfer, respectively (abstracts checked).

These results concern different quantities and are recorded here rather than
added as unused bibliography entries. No earlier improvement of the uniform
`Omega(log log a)` **mean-length** bound was identified. This conclusion is
limited to the literature located and the accessible texts. The unpublished
upper-bound proof has not been independently examined here; the maintainer's
ongoing upper-bound refinement should receive a separate stable citation when
available. Neither affects the attribution of the mean bound to Erdős–Shallit.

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
(cd research/october && export SOURCE_DATE_EPOCH=1792368000 FORCE_SOURCE_DATE=1 &&
  for pass in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error pierce-length-mean.tex || exit
  done)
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
(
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
rm -r "$repro_dir"
)
```

The subshell keeps `set -eu` from exiting an interactive shell when a `diff` fails.
On failure the temporary directory is kept for inspection.

The whole block takes about a minute on a current machine; `shcn_model` is the
slowest step, followed by `table_se.py` and `tuned`. The outputs were checked on
glibc x86-64 with Python 3.10–3.12; the model's floating-point logarithms could
differ on other platforms. The regression suite reproduces
`data/fixed_a_1e6.txt`, so a separate C-data command is unnecessary.

The workflow in `.github/workflows/ci.yml` runs the faster checks on each push
and pull request (pushes only on `main`, on a pinned `ubuntu-24.04` runner so that
the PDF text comparison is stable). It uses immutable action and validator revisions. It has not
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
| Comparator config path | `comparator.json` (must be entered explicitly; the validator rejects a blank path) |
| Metadata path | Leave blank (`formalization.yaml`) |
| Responsible author and maintainer | Jason Davies |
| Scope | Twelve declarations listed in `comparator.json`; no random-model conjecture |

Remaining steps:

1. Review the mathematical statements and the authorship, AI-use, and review
   disclosures in `formalization.yaml`; the existing paper records author
   self-review, but this pass does not constitute independent human review.
2. Merge the `review-fixes` branch into `main`, create a public GitHub
   repository, push the exact snapshot, and check CI. Record the full result of
   `git rev-parse HEAD`.
3. Submit that public snapshot through Palomar, complete its authorization
   process, and retain the status-page link. Palomar's full mechanical and
   editorial checks remain outstanding; the local checks do not certify that
   those will pass. Registration is a later explicit decision by the maintainer.

Palomar's license detector could not be installed in this development environment
because Ruby development headers are absent. The canonical-text comparison above
passed; the registry's own license detection remains part of its full verification.
The registry will also perform its complete import-closure, source-integrity,
and public-snapshot checks. No submission or registration request has been sent.
