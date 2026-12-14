module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Mean length of finite Pierce expansions: independent statement surface

For integers `1 ≤ b ≤ a`, start at `b`, repeatedly replace the positive remainder
`m` by `a % m`, and stop at zero. `len a b` counts the positive terms. The main
result is a uniform lower-tail bound at every depth `c * sqrt(log a)` with
`c < sqrt 2`; it implies the same lower bound for the mean, including the mean
restricted to coprime numerators. We also record the small-digit occupancy
estimate, the exact gcd identities, and the standard Pierce normalization.

This file imports only Mathlib. All definitions are given in full; the thirteen
proof holes are deliberate. `Solution.lean` imports the completed proofs under
the same declaration names. Comparator checks their types and proof axioms.
The random model and the paper's conjecture are not part of this submission.

Indexing starts at zero here and at one in the paper. `rem` is only used up to
the first zero in the expansion results: Lean defines `a % 0 = a`, so the total
sequence restarts after that zero. The recursively defined `len` stops there.
`gcd_step` and `stop_iff` need no such restriction: they hold at every index.
-/

@[expose] public section

open Real Filter

namespace PierceLengthMean

/-- The remainder chain `m₀ = b`, `m_{i+1} = a mod m_i`. Only indices `i < len a b` matter
(after reaching `0` the chain continues with `a mod 0 = a`). -/
def rem (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => a % rem a b i

/-- The `i`-th Pierce digit `⌊a / m_i⌋` (0-indexed). -/
def digit (a b i : ℕ) : ℕ := a / rem a b i

/-- `len a b = L(b, a)`: the number of positive terms of the remainder chain started at `b`. -/
def len (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => len a (a % (m + 1)) + 1
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- Erdős–Shallit's mean length `Q(a) = (1/a) ∑_{b=1}^{a} L(b, a)`. -/
noncomputable def meanLen (a : ℕ) : ℝ := (∑ b ∈ Finset.Icc 1 a, (len a b : ℝ)) / a

/-- The numerators `1 ≤ b ≤ a` coprime to `a`. -/
def coprimeNums (a : ℕ) : Finset ℕ := (Finset.Icc 1 a).filter (Nat.Coprime a)

/-- Mean length over numerators coprime to `a`. -/
noncomputable def meanLenCoprime (a : ℕ) : ℝ :=
  (∑ b ∈ coprimeNums a, (len a b : ℝ)) / (coprimeNums a).card

/-- Digit occupancy: the number of `1 ≤ b ≤ a` such that `r` is a Pierce digit of `b / a`. -/
def occ (a r : ℕ) : ℕ :=
  ((Finset.Icc 1 a).filter fun b => ∃ i < len a b, digit a b i = r).card

/-- `g_i = gcd(m_i, a)`. -/
def gg (a b i : ℕ) : ℕ := Nat.gcd (rem a b i) a
/-- `μ_i = m_i / g_i`. -/
def mu (a b i : ℕ) : ℕ := rem a b i / gg a b i
/-- `A_i = a / g_i`. -/
def AA (a b i : ℕ) : ℕ := a / gg a b i
/-- `c_i = gcd(q_i, A_i)`. -/
def cc (a b i : ℕ) : ℕ := Nat.gcd (digit a b i) (AA a b i)

/-- Theorem 1: exponentially few numerators terminate below c sqrt(log a), for every c < sqrt 2. -/
theorem lower_tail {c : ℝ} (hc : c < √2) :
    ∃ η > 0, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * √(log a)).card : ℕ) : ℝ) ≤
        a * exp (-(η * √(log a))) := by
  sorry

/-- Corollary 2: the mean over all 1 ≤ b ≤ a is eventually at least c sqrt(log a). -/
theorem mean_lower {c : ℝ} (hc : c < √2) :
    ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLen a := by
  sorry

/-- Corollary 2: the same lower bound holds for the average over coprime numerators. -/
theorem mean_lower_coprime {c : ℝ} (hc : c < √2) :
    ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLenCoprime a := by
  sorry

/-- Proposition 10: a uniform relative error O(exp(-sqrt(log a)/2)) for small-digit occupancy. -/
theorem occupancy : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ r : ℕ,
    2 ≤ r → log r ≤ 0.6 * √(log a) →
      |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
        C * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  sorry

/-- Proposition 10 with constant 2 + 4 exp 3 and threshold a ≥ ceil(exp 13). -/
theorem occupancy_explicit (a : ℕ) (ha : ⌈exp 13⌉₊ ≤ a) (r : ℕ) (hr : 2 ≤ r)
    (hlog : log r ≤ 0.4 * √(log a)) :
    |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
      (2 + 4 * exp 3) * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  sorry

/-- Proposition 10 in the wider range, with constant 6 and threshold a ≥ ceil(exp 4096). -/
theorem occupancy_wide_explicit (a : ℕ) (ha : ⌈exp 4096⌉₊ ≤ a) (r : ℕ) (hr : 2 ≤ r)
    (hlog : log r ≤ 0.6 * √(log a)) :
    |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
      6 * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  sorry

/-- Lemma 11(i): exact gcd, reduced denominator, reduced remainder, and quotient recurrences. -/
theorem gcd_step {a b i : ℕ} (ha : 0 < a) :
    gg a b (i + 1) = gg a b i * cc a b i ∧ AA a b (i + 1) = AA a b i / cc a b i ∧
      mu a b (i + 1) = (AA a b i % mu a b i) / cc a b i ∧ digit a b i = AA a b i / mu a b i := by
  sorry

/-- Lemma 11(i): the arithmetic gain divides the reduced remainder before cancellation. -/
lemma cc_dvd_mod {a b i : ℕ} (ha : 0 < a) : cc a b i ∣ AA a b i % mu a b i := by
  sorry

/-- Lemma 11(ii): a positive term is the last term exactly when its reduced remainder is one. -/
theorem stop_iff {a b i : ℕ} (ha : 0 < a) :
    rem a b (i + 1) = 0 ↔ mu a b i = 1 := by
  sorry

/-- Lemma 11(iii): the logarithmic shrink and arithmetic gains telescope to log(mu_0) ≤ log a. -/
theorem budget {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∑ i ∈ Finset.range (len a b - 1),
        (Real.log ((mu a b i : ℝ) / ((AA a b i % mu a b i : ℕ) : ℝ)) + Real.log (cc a b i)) =
      Real.log (mu a b 0) ∧ Real.log (mu a b 0) ≤ Real.log a := by
  sorry

/-- The finite alternating reciprocal-product sum is exactly the rational number b/a. -/
theorem pierce_expansion {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (b : ℚ) / a =
      ∑ i ∈ Finset.range (len a b),
        (-1 : ℚ) ^ i / ∏ j ∈ Finset.range (i + 1), (digit a b j : ℚ) := by
  sorry

/-- The digits strictly increase before the first zero remainder. -/
lemma digit_strictMonoOn {a b i j : ℕ} (hij : i < j) (hj : j < len a b) :
    digit a b i < digit a b j := by
  sorry

/-- The last two digits differ by at least two, fixing the standard finite-expansion
normalization. -/
theorem last_digit_gap {a b : ℕ} (hba : b ≤ a) (h : 2 ≤ len a b) :
    digit a b (len a b - 2) + 2 ≤ digit a b (len a b - 1) := by
  sorry

end PierceLengthMean
