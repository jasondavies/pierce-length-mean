module

public import PierceLengthMean.Chain

/-!
# `len` is the length of the standard Pierce expansion

For `1 ≤ b ≤ a` the digits `q_i = digit a b i` (`i < len a b`) satisfy
`b / a = 1/q₀ - 1/(q₀q₁) + ⋯ + (-1)^{L-1}/(q₀⋯q_{L-1})`, they strictly increase, and the
last two differ by at least `2`. This is the normalization under which finite Pierce
expansions are unique (Shallit 1986), so `len a b` is the Pierce length `L(b, a)` of
Erdős–Shallit.
-/

@[expose] public section

namespace PierceLengthMean

lemma cQ_digit_eq_prod (a b k : ℕ) :
    (cQ (digit a b) k : ℚ) = ∏ j ∈ Finset.range k, (digit a b j : ℚ) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih => rw [cQ, Finset.prod_range_succ]; push_cast; rw [ih]; ring

lemma conv_ratio {a b : ℕ} (hba : b ≤ a) :
    ∀ k ≤ len a b, (cP (digit a b) k : ℚ) / cQ (digit a b) k =
      ∑ i ∈ Finset.range k,
        (-1 : ℚ) ^ i / ∏ j ∈ Finset.range (i + 1), (digit a b j : ℚ) := by
  intro k
  induction k with
  | zero => intro _; simp [cP, cQ]
  | succ k ih =>
    intro hk
    have hq : (0 : ℚ) < digit a b k := by exact_mod_cast digit_pos hba (by omega)
    have hQ : (0 : ℚ) < cQ (digit a b) k := by
      rw [cQ_digit_eq_prod]
      exact Finset.prod_pos fun j hj =>
        by exact_mod_cast digit_pos hba (by simp at hj; omega)
    rw [Finset.sum_range_succ, ← ih (by omega), ← cQ_digit_eq_prod, cQ, cP]
    push_cast
    field_simp

/-- The Pierce expansion of `b / a`. -/
theorem pierce_expansion {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (b : ℚ) / a =
      ∑ i ∈ Finset.range (len a b),
        (-1 : ℚ) ^ i / ∏ j ∈ Finset.range (i + 1), (digit a b j : ℚ) := by
  have ha : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hQ : (0 : ℚ) < cQ (digit a b) (len a b) := by
    rw [cQ_digit_eq_prod]
    exact Finset.prod_pos fun j hj => by exact_mod_cast digit_pos hba (by simpa using hj)
  rw [← conv_ratio hba _ le_rfl]
  have h := conv_identity a b (len a b)
  rw [rem_len] at h
  have h' : (a : ℚ) * cP (digit a b) (len a b) = b * cQ (digit a b) (len a b) := by
    have : (a : ℤ) * cP (digit a b) (len a b) = b * cQ (digit a b) (len a b) := by
      simp at h; linarith
    exact_mod_cast this
  rw [div_eq_div_iff ha.ne' hQ.ne']
  linarith

/-- The last two digits differ by at least `2`. -/
theorem last_digit_gap {a b : ℕ} (hba : b ≤ a) (h : 2 ≤ len a b) :
    digit a b (len a b - 2) + 2 ≤ digit a b (len a b - 1) := by
  set k := len a b - 2 with hk
  have hk1 : len a b - 1 = k + 1 := by omega
  rw [hk1]
  have hm : 0 < rem a b k := rem_pos_of_lt_len (by omega)
  have hm1 : 0 < rem a b (k + 1) := rem_pos_of_lt_len (by omega)
  have h0 : rem a b (k + 2) = 0 := by
    have := rem_len a b; rwa [show len a b = k + 2 by omega] at this
  have hlt : rem a b (k + 1) < rem a b k := by
    change a % rem a b k < rem a b k; exact Nat.mod_lt _ hm
  -- `m_{k+1}` divides `a`, and `a = q m_k + m_{k+1}`
  have hdvd : rem a b (k + 1) ∣ a := Nat.dvd_of_mod_eq_zero h0
  obtain ⟨c, hc⟩ := hdvd
  have hdiv : a = digit a b k * rem a b k + rem a b (k + 1) := by
    change a = a / rem a b k * rem a b k + a % rem a b k
    exact (Nat.div_add_mod' a (rem a b k)).symm
  have hq1 : digit a b (k + 1) = c := by
    change a / rem a b (k + 1) = c
    exact Nat.div_eq_of_eq_mul_left hm1 (by rw [Nat.mul_comm]; exact hc)
  rw [hq1]
  -- `c m' = q m + m'` with `m > m'`, so `c - 1 = q m / m' > q`
  have hqpos : 0 < digit a b k := digit_pos hba (by omega)
  nlinarith [hc, hdiv, hlt, hqpos, hm1]

end PierceLengthMean
