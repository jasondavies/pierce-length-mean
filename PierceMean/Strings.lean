import PierceMean.Defs

/-! # Strictly increasing digit strings with bounded product (paper, Lemma 6) -/

namespace PierceMean

/-- `Str X j P n`: strictly increasing strings of integers `> j`, of length `< n`, whose product
times `P` is at most `X`. Built recursively by the first digit. -/
noncomputable def Str (X : ℝ) : ℕ → ℕ → ℕ → Finset (List ℕ)
  | _, _, 0 => ∅
  | j, P, n + 1 =>
      insert [] ((Finset.Ioc j ⌊X / (P : ℝ)⌋₊).biUnion fun m => (Str X m (P * m) n).image (m :: ·))

lemma nil_mem_Str (X : ℝ) (j P n : ℕ) : [] ∈ Str X j P (n + 1) := by sorry

lemma cons_mem_Str {X : ℝ} {j P n m : ℕ} {p : List ℕ} :
    m :: p ∈ Str X j P (n + 1) ↔ j < m ∧ m ≤ ⌊X / (P : ℝ)⌋₊ ∧ p ∈ Str X m (P * m) n := by sorry

/-- Every admissible string lies in `Str`. -/
theorem mem_Str (X : ℝ) : ∀ (p : List ℕ) (j P n : ℕ), 1 ≤ P → List.IsChain (· < ·) (j :: p) →
    p.length < n → (P : ℝ) * (p.prod : ℝ) ≤ X → p ∈ Str X j P n := by sorry

lemma Str_mono (X : ℝ) (j P n : ℕ) : Str X j P n ⊆ Str X j P (n + 1) := by sorry

/-- Rankin's bound, in recursive form. -/
theorem card_Str_le (X ε : ℝ) (hε : 0 < ε) : ∀ (n j P : ℕ), 1 ≤ P → (P : ℝ) ≤ X →
    ((Str X j P n).card : ℝ) ≤
      (X / P) ^ (1 + ε) * ∏ m ∈ Finset.Ioc j ⌊X⌋₊, (1 + (m : ℝ) ^ (-(1 + ε))) := by sorry

/-- Lemma 6: `S(X) ≤ X^{1+ε} e^{1 + 1/ε}`. -/
theorem card_Str_le_exp (X ε : ℝ) (hε : 0 < ε) (hX : 1 ≤ X) (n : ℕ) :
    ((Str X 0 1 n).card : ℝ) ≤ X ^ (1 + ε) * Real.exp (1 + 1 / ε) := by sorry

end PierceMean
