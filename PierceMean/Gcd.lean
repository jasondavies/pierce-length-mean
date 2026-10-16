import PierceMean.Chain

/-! # The gcd structure of the chain (paper, Lemma 11) -/

namespace PierceMean

/-- `g_i = gcd(m_i, a)`. -/
def gg (a b i : ℕ) : ℕ := Nat.gcd (rem a b i) a
/-- `μ_i = m_i / g_i`. -/
def mu (a b i : ℕ) : ℕ := rem a b i / gg a b i
/-- `A_i = a / g_i`. -/
def AA (a b i : ℕ) : ℕ := a / gg a b i
/-- `c_i = gcd(q_i, A_i)`. -/
def cc (a b i : ℕ) : ℕ := Nat.gcd (digit a b i) (AA a b i)

/-- Lemma 11(i). -/
theorem gcd_step {a b i : ℕ} (ha : 0 < a) (hm : rem a b i ≠ 0) :
    gg a b (i + 1) = gg a b i * cc a b i ∧ AA a b (i + 1) = AA a b i / cc a b i ∧
      mu a b (i + 1) = (AA a b i % mu a b i) / cc a b i ∧ digit a b i = AA a b i / mu a b i := by
  sorry

/-- Lemma 11(ii). -/
theorem stop_iff {a b i : ℕ} (ha : 0 < a) (hm : rem a b i ≠ 0) :
    rem a b (i + 1) = 0 ↔ mu a b i = 1 := by
  sorry

/-- Lemma 11(iii): the budget identity. -/
theorem budget {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∑ i ∈ Finset.range (len a b - 1),
        (Real.log ((mu a b i : ℝ) / ((AA a b i % mu a b i : ℕ) : ℝ)) + Real.log (cc a b i)) =
      Real.log (mu a b 0) ∧ Real.log (mu a b 0) ≤ Real.log a := by
  sorry

end PierceMean
