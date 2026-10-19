module

public import PierceLengthMean.Chain

@[expose] public section

/-! # The gcd structure of the chain (paper, Lemma 11) -/

namespace PierceLengthMean

/-- `g_i = gcd(m_i, a)`. -/
def gg (a b i : ℕ) : ℕ := Nat.gcd (rem a b i) a
/-- `μ_i = m_i / g_i`. -/
def mu (a b i : ℕ) : ℕ := rem a b i / gg a b i
/-- `A_i = a / g_i`. -/
def AA (a b i : ℕ) : ℕ := a / gg a b i
/-- `c_i = gcd(q_i, A_i)`. -/
def cc (a b i : ℕ) : ℕ := Nat.gcd (digit a b i) (AA a b i)

lemma gg_pos {a b i : ℕ} (ha : 0 < a) : 0 < gg a b i := Nat.gcd_pos_of_pos_right _ ha

lemma rem_eq_mu_mul (a b i : ℕ) : rem a b i = mu a b i * gg a b i :=
  (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm

lemma a_eq_AA_mul (a b i : ℕ) : a = AA a b i * gg a b i :=
  (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

lemma coprime_mu_AA {a b i : ℕ} (_ha : 0 < a) : Nat.Coprime (mu a b i) (AA a b i) :=
  Nat.coprime_div_gcd_div_gcd (gg_pos _ha)

lemma mu_pos {a b i : ℕ} (_ha : 0 < a) (hm : rem a b i ≠ 0) : 0 < mu a b i := by
  have := rem_eq_mu_mul a b i
  rcases Nat.eq_zero_or_pos (mu a b i) with h | h
  · rw [h, zero_mul] at this; exact absurd this hm
  · exact h

lemma digit_eq_div {a b i : ℕ} (ha : 0 < a) : digit a b i = AA a b i / mu a b i := by
  show a / rem a b i = _
  calc a / rem a b i = (AA a b i * gg a b i) / (mu a b i * gg a b i) := by
        rw [← a_eq_AA_mul, ← rem_eq_mu_mul]
    _ = _ := Nat.mul_div_mul_right _ _ (gg_pos ha)

lemma rem_succ_eq_mod (a b i : ℕ) :
    rem a b (i + 1) = (AA a b i % mu a b i) * gg a b i := by
  show a % rem a b i = _
  calc a % rem a b i = (AA a b i * gg a b i) % (mu a b i * gg a b i) := by
        rw [← a_eq_AA_mul, ← rem_eq_mu_mul]
    _ = _ := Nat.mul_mod_mul_right _ _ _

/-- `gcd(A % μ, A) = gcd(A / μ, A)` when `μ` and `A` are coprime. -/
lemma gcd_mod_eq {A μ : ℕ} (h : Nat.Coprime μ A) : Nat.gcd (A % μ) A = Nat.gcd (A / μ) A := by
  have hr : Nat.Coprime μ (A % μ) := by
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact h
  have hA : μ * (A / μ) + A % μ = A := Nat.div_add_mod A μ
  generalize A % μ = r at hr hA ⊢
  generalize A / μ = q at hA ⊢
  subst hA
  rw [Nat.gcd_add_self_right, Nat.gcd_mul_right_add_right, Nat.gcd_comm,
    Nat.Coprime.gcd_mul_left_cancel _ hr, Nat.gcd_comm]

lemma cc_pos {a b i : ℕ} (ha : 0 < a) : 0 < cc a b i := by
  apply Nat.gcd_pos_of_pos_right
  have := a_eq_AA_mul a b i
  rcases Nat.eq_zero_or_pos (AA a b i) with h | h
  · rw [h, zero_mul] at this; omega
  · exact h

lemma cc_dvd_mod {a b i : ℕ} (ha : 0 < a) : cc a b i ∣ AA a b i % mu a b i := by
  have hA : cc a b i ∣ AA a b i := Nat.gcd_dvd_right _ _
  have hq : cc a b i ∣ AA a b i / mu a b i := by
    rw [← digit_eq_div ha]; exact Nat.gcd_dvd_left _ _
  have h := Nat.div_add_mod (AA a b i) (mu a b i)
  rw [← h] at hA
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left hq _)).mp hA

/-- Lemma 11(i). -/
theorem gcd_step {a b i : ℕ} (ha : 0 < a) (_hm : rem a b i ≠ 0) :
    gg a b (i + 1) = gg a b i * cc a b i ∧ AA a b (i + 1) = AA a b i / cc a b i ∧
      mu a b (i + 1) = (AA a b i % mu a b i) / cc a b i ∧ digit a b i = AA a b i / mu a b i := by
  have hcop := coprime_mu_AA (b := b) (i := i) ha
  have hc : Nat.gcd (AA a b i % mu a b i) (AA a b i) = cc a b i := by
    rw [gcd_mod_eq hcop, cc, digit_eq_div ha]
  have hgg : gg a b (i + 1) = gg a b i * cc a b i := by
    calc gg a b (i + 1) = Nat.gcd ((AA a b i % mu a b i) * gg a b i) (AA a b i * gg a b i) := by
          rw [← a_eq_AA_mul, ← rem_succ_eq_mod]; rfl
      _ = gg a b i * cc a b i := by rw [Nat.gcd_mul_right, hc, mul_comm]
  refine ⟨hgg, ?_, ?_, digit_eq_div ha⟩
  · rw [AA, hgg, ← Nat.div_div_eq_div_mul]; rfl
  · rw [mu, hgg, rem_succ_eq_mod, mul_comm (gg a b i), Nat.mul_div_mul_right _ _ (gg_pos ha)]

/-- Lemma 11(ii). -/
theorem stop_iff {a b i : ℕ} (ha : 0 < a) (_hm : rem a b i ≠ 0) :
    rem a b (i + 1) = 0 ↔ mu a b i = 1 := by
  have hcop := coprime_mu_AA (b := b) (i := i) ha
  rw [rem_succ_eq_mod]
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h | h
    · exact Nat.Coprime.eq_one_of_dvd hcop (Nat.dvd_of_mod_eq_zero h)
    · exact absurd h (gg_pos ha).ne'
  · intro h; rw [h, Nat.mod_one, zero_mul]

/-- Lemma 11(iii): the budget identity. -/
theorem budget {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∑ i ∈ Finset.range (len a b - 1),
        (Real.log ((mu a b i : ℝ) / ((AA a b i % mu a b i : ℕ) : ℝ)) + Real.log (cc a b i)) =
      Real.log (mu a b 0) ∧ Real.log (mu a b 0) ≤ Real.log a := by
  have ha : 0 < a := by omega
  have hL := len_pos (a := a) hb
  have hmu0 : 0 < mu a b 0 := mu_pos ha (by show b ≠ 0; omega)
  refine ⟨?_, ?_⟩
  · have key : ∀ i ∈ Finset.range (len a b - 1),
        (Real.log ((mu a b i : ℝ) / ((AA a b i % mu a b i : ℕ) : ℝ)) + Real.log (cc a b i)) =
          Real.log (mu a b i) - Real.log (mu a b (i + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hm : rem a b i ≠ 0 := (rem_pos_of_lt_len (by omega)).ne'
      have hm' : rem a b (i + 1) ≠ 0 := (rem_pos_of_lt_len (by omega)).ne'
      obtain ⟨-, -, hmu, -⟩ := gcd_step ha hm
      have hr : AA a b i % mu a b i = mu a b (i + 1) * cc a b i := by
        rw [hmu, Nat.div_mul_cancel (cc_dvd_mod ha)]
      have h1 : (0 : ℝ) < mu a b i := by exact_mod_cast mu_pos ha hm
      have h2 : (0 : ℝ) < mu a b (i + 1) := by exact_mod_cast mu_pos ha hm'
      have h3 : (0 : ℝ) < cc a b i := by exact_mod_cast cc_pos ha
      rw [hr]; push_cast
      rw [Real.log_div h1.ne' (by positivity), Real.log_mul h2.ne' h3.ne']
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_range_sub']
    have hlast : mu a b (len a b - 1) = 1 := by
      have hm : rem a b (len a b - 1) ≠ 0 := (rem_pos_of_lt_len (by omega)).ne'
      refine (stop_iff ha hm).mp ?_
      rw [Nat.sub_add_cancel hL]; exact rem_len a b
    rw [hlast]; simp
  · apply Real.log_le_log (by exact_mod_cast hmu0)
    have : mu a b 0 ≤ a := le_trans (Nat.div_le_self _ _) hba
    exact_mod_cast this

end PierceLengthMean
