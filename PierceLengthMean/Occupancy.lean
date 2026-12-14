module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PierceLengthMean.Count

/-! # Digit occupancy (paper, Proposition 10) -/

@[expose] public section

open Real

namespace PierceLengthMean

/-- The exponent inequality `-tℓ/2 + (q-1)/t ≤ -s/2` with `t = 1/ρ`. -/
lemma occ_exponent (ℓ s ρ q : ℝ) (hs : s ^ 2 = ℓ) (hs0 : 0 ≤ s) (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ 0.4 * s) (hq : q ≤ exp 1) :
    -((1 / ρ) * ℓ / 2) + (q - 1) / (1 / ρ) ≤ -(s / 2) := by
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hρ0 : 0 < ρ := by linarith
  have h1 : (q - 1) / (1 / ρ) = (q - 1) * ρ := by field_simp
  have h2 : (q - 1) * ρ ≤ 0.75 * s := by nlinarith
  have h3 : 1.25 * s ≤ (1 / ρ) * ℓ / 2 := by
    rw [show (1 / ρ) * ℓ / 2 = ℓ / (2 * ρ) by field_simp, le_div_iff₀ (by positivity)]
    nlinarith
  rw [h1]; linarith

lemma occ_T1 (A R s Y X t E : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) (hlogX : log X = Y)
    (hX : 0 < X) (hE : E ≤ exp ((R ^ t - 1) / t - log (R + 1) + log 2))
    (hkey : -(t * Y) + (R ^ t - 1) / t ≤ -(s / 2)) :
    A * (X ^ (-t) * E) ≤ 2 * (A / (R + 1) * exp (-(s / 2))) := by
  have hXt : X ^ (-t) = exp (-(t * Y)) := by
    rw [Real.rpow_def_of_pos hX, hlogX]; ring_nf
  have hR1 : 0 < R + 1 := by linarith
  have : X ^ (-t) * E ≤ exp (-(s / 2)) / (R + 1) * 2 := by
    calc X ^ (-t) * E ≤ exp (-(t * Y)) * exp ((R ^ t - 1) / t - log (R + 1) + log 2) := by
          rw [hXt]; exact mul_le_mul_of_nonneg_left hE (exp_pos _).le
      _ = exp (-(t * Y) + (R ^ t - 1) / t - log (R + 1) + log 2) := by
          rw [← exp_add]; ring_nf
      _ ≤ exp (-(s / 2) - log (R + 1) + log 2) := by
          apply exp_le_exp.mpr; linarith
      _ = exp (-(s / 2)) / (R + 1) * 2 := by
          rw [exp_add, exp_sub, exp_log hR1, exp_log (by norm_num)]
  calc A * (X ^ (-t) * E) ≤ A * (exp (-(s / 2)) / (R + 1) * 2) :=
        mul_le_mul_of_nonneg_left this hA
    _ = 2 * (A / (R + 1) * exp (-(s / 2))) := by ring

lemma occ_T2 (A R s ℓ c : ℝ) (hA : A = exp ℓ) (hR1 : 1 ≤ R) (hRs : R ≤ exp (0.4 * s))
    (hs : s ^ 2 = ℓ) (hs36 : 3.6 ≤ s) (hc : c ≤ exp (3 * ℓ / 4) * exp 3) :
    2 * c ≤ 4 * exp 3 * (A / (R + 1) * exp (-(s / 2))) := by
  have hR0 : 0 < R + 1 := by linarith
  have h1 : exp (3 * ℓ / 4) * (R + 1) ≤ 2 * (A * exp (-(s / 2))) := by
    calc exp (3 * ℓ / 4) * (R + 1) ≤ exp (3 * ℓ / 4) * (2 * exp (0.4 * s)) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le; linarith
      _ = 2 * exp (3 * ℓ / 4 + 0.4 * s) := by rw [exp_add]; ring
      _ ≤ 2 * exp (ℓ + -(s / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num); apply exp_le_exp.mpr; nlinarith
      _ = 2 * (A * exp (-(s / 2))) := by rw [exp_add, hA]
  have h2 : exp (3 * ℓ / 4) ≤ 2 * (A / (R + 1) * exp (-(s / 2))) := by
    rw [show 2 * (A / (R + 1) * exp (-(s / 2))) = 2 * (A * exp (-(s / 2))) / (R + 1) by ring,
      le_div_iff₀ hR0]
    exact h1
  have h3 : 0 < exp (3 : ℝ) := exp_pos _
  nlinarith

/-- **Proposition 10**, with explicit constants: for `a ≥ e^13` and
`2 ≤ r ≤ exp(0.4 √(log a))`,
`|occ_a(r) - a/(r+1)| ≤ (2 + 4e³) · a/(r+1) · exp(-√(log a)/2)`. -/
theorem occupancy_explicit (a : ℕ) (ha : ⌈exp 13⌉₊ ≤ a) (r : ℕ) (hr : 2 ≤ r)
    (hlog : log r ≤ 0.4 * √(log a)) :
    |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
      (2 + 4 * exp 3) * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  have hceil : ((⌈exp 13⌉₊ : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hR2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set A : ℝ := (a : ℝ) with hAdef
  set R : ℝ := (r : ℝ) with hRdef
  set ℓ := log A with hℓ
  set s := √ℓ with hsdef
  have hA13 : exp 13 ≤ A := by
    have := Nat.le_ceil (exp 13)
    linarith
  have hA0 : 0 < A := lt_of_lt_of_le (exp_pos _) hA13
  have hAexp : A = exp ℓ := (exp_log hA0).symm
  have hℓ13 : 13 ≤ ℓ := by
    rw [hℓ, ← log_exp 13]; exact log_le_log (exp_pos _) hA13
  have hs2 : s ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs36 : 3.6 ≤ s := by nlinarith
  have hR0 : 0 < R := by linarith
  have hr1 : 1 ≤ r := by omega
  -- parameters
  set X : ℝ := √A with hXdef
  have hX1 : 1 ≤ X := Real.one_le_sqrt.mpr (by linarith [add_one_le_exp (13 : ℝ)])
  have hX0 : 0 < X := by linarith
  have hlogX : log X = ℓ / 2 := Real.log_sqrt hA0.le
  set ρ : ℝ := max 1 (log R) with hρdef
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := by linarith
  have hρs : ρ ≤ 0.4 * s := max_le (by linarith) hlog
  set t : ℝ := 1 / ρ with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one hρ0]; exact hρ1
  have hRt : R ^ t ≤ exp 1 := by
    rw [Real.rpow_def_of_pos hR0]
    apply exp_le_exp.mpr
    rw [htdef, mul_one_div, div_le_one hρ0]; exact le_max_right _ _
  -- the two error terms
  have hE := E_le t ht0 ht1 r hr1
  have hT1 : A * (X ^ (-t) * E t r 0) ≤ 2 * (A / (R + 1) * exp (-(s / 2))) := by
    refine occ_T1 A R s (ℓ / 2) X t _ hA0.le hR0.le hlogX hX0 hE ?_
    have := occ_exponent ℓ s ρ (R ^ t) hs2 hs0 hρ1 hρs hRt
    simpa [htdef, mul_div_assoc] using this
  have hcard : ((Str X 0 1 (r + 1)).card : ℝ) ≤ exp (3 * ℓ / 4) * exp 3 := by
    have := card_Str_le_exp X (1 / 2) (by norm_num) hX1 (r + 1)
    rw [Real.rpow_def_of_pos hX0, hlogX] at this
    convert this using 2 <;> norm_num; ring
  have hRs : R ≤ exp (0.4 * s) := by
    rw [← exp_log hR0]; exact exp_le_exp.mpr hlog
  have hT2 := occ_T2 A R s ℓ _ hAexp (by linarith) hRs hs2 hs36 hcard
  -- upper and lower bounds on occ
  have hup := occ_le a r X hX1 hr1
  have hsum := sum_wtR_le X t hX0 ht0.le r (r + 1) 0 1 le_rfl
  have hsum' : ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p ≤ X ^ (-t) * E t r 0 := by
    convert hsum using 2
    rw [Nat.cast_one, one_div, Real.inv_rpow hX0.le, Real.rpow_neg hX0.le]
  have hlow := occ_ge a r X t hX1 ht0.le hr1
  have hc0 : (0 : ℝ) ≤ ((Str X 0 1 (r + 1)).card : ℝ) := Nat.cast_nonneg _
  have hmul : A * ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p ≤ A * (X ^ (-t) * E t r 0) :=
    mul_le_mul_of_nonneg_left hsum' hA0.le
  rw [show (2 + 4 * exp 3) * (A / (R + 1)) * exp (-(s / 2)) =
      2 * (A / (R + 1) * exp (-(s / 2))) + 4 * exp 3 * (A / (R + 1) * exp (-(s / 2))) by ring]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The original smaller-range asymptotic, retained with its smaller explicit threshold. -/
theorem occupancy_small : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ r : ℕ,
    2 ≤ r → log r ≤ 0.4 * √(log a) →
      |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
        C * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) :=
  ⟨2 + 4 * exp 3, ⌈exp 13⌉₊, occupancy_explicit⟩

/-- The wider-range exponent estimate with cutoff `log X = s² - 4s`. -/
lemma occ_wide_exponent (s ρ q : ℝ) (hs : 64 ≤ s) (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ 0.6 * s) (hq : q ≤ exp 1) :
    -((1 / ρ) * (s ^ 2 - 4 * s)) + (q - 1) / (1 / ρ) ≤ -(s / 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hq' : q - 1 ≤ 1.75 := by linarith [Real.exp_one_lt_d9]
  have h1 : (q - 1) / (1 / ρ) = (q - 1) * ρ := by field_simp
  have h2 : (q - 1) * ρ ≤ 1.05 * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') hρ0.le]
  have h3 : 1.55 * s ≤ (1 / ρ) * (s ^ 2 - 4 * s) := by
    rw [show (1 / ρ) * (s ^ 2 - 4 * s) = (s ^ 2 - 4 * s) / ρ by ring,
      le_div_iff₀ hρ0]
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hs),
      mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hρ)]
  rw [h1]
  linarith

/-- **Proposition 10**, wider range: constant 6 and threshold `a ≥ e^4096`. -/
theorem occupancy_wide_explicit (a : ℕ) (ha : ⌈exp 4096⌉₊ ≤ a) (r : ℕ) (hr : 2 ≤ r)
    (hlog : log r ≤ 0.6 * √(log a)) :
    |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
      6 * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  have hceil : ((⌈exp 4096⌉₊ : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hR2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set A : ℝ := (a : ℝ) with hAdef
  set R : ℝ := (r : ℝ) with hRdef
  set ℓ := log A with hℓ
  set s := √ℓ with hsdef
  have hAlarge : exp 4096 ≤ A := by linarith [Nat.le_ceil (exp 4096)]
  have hA0 : 0 < A := lt_of_lt_of_le (exp_pos _) hAlarge
  have hAexp : A = exp ℓ := (exp_log hA0).symm
  have hℓlarge : 4096 ≤ ℓ := by
    rw [hℓ, ← log_exp 4096]; exact log_le_log (exp_pos _) hAlarge
  have hs2 : s ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs64 : 64 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hr1 : 1 ≤ r := by omega
  set X := exp (s ^ 2 - 4 * s) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_exp_iff.mpr (by nlinarith)
  have hX0 : 0 < X := exp_pos _
  have hlogX : log X = s ^ 2 - 4 * s := log_exp _
  set ρ : ℝ := max 1 (log R) with hρdef
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := by linarith
  have hρs : ρ ≤ 0.6 * s := max_le (by linarith) hlog
  set t : ℝ := 1 / ρ with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one hρ0]; exact hρ1
  have hRt : R ^ t ≤ exp 1 := by
    rw [Real.rpow_def_of_pos hR0]
    apply exp_le_exp.mpr
    rw [htdef, mul_one_div, div_le_one hρ0]; exact le_max_right _ _
  have hT1 : A * (X ^ (-t) * E t r 0) ≤ 2 * (A / (R + 1) * exp (-(s / 2))) := by
    refine occ_T1 A R s (s ^ 2 - 4 * s) X t _ hA0.le hR0.le hlogX hX0
      (E_le t ht0 ht1 r hr1) ?_
    exact occ_wide_exponent s ρ (R ^ t) hs64 hρ1 hρs hRt
  have hcard : ((Str X 0 1 (r + 1)).card : ℝ) ≤ exp (ℓ - 2 * s) := by
    have h := card_Str_le_exp X (1 / s) (by positivity) hX1 (r + 1)
    rw [Real.rpow_def_of_pos hX0, hlogX, ← exp_add] at h
    have heq : (s ^ 2 - 4 * s) * (1 + 1 / s) + (1 + 1 / (1 / s)) =
        ℓ - 2 * s - 3 := by rw [← hs2]; field_simp; ring
    rw [heq] at h
    exact h.trans (exp_le_exp.mpr (by linarith))
  have hRs : R ≤ exp (0.6 * s) := by
    rw [← exp_log hR0]; exact exp_le_exp.mpr hlog
  have hT2 : 2 * ((Str X 0 1 (r + 1)).card : ℝ) ≤
      4 * (A / (R + 1) * exp (-(s / 2))) := by
    have h1 : exp (ℓ - 2 * s) * (R + 1) ≤ 2 * (A * exp (-(s / 2))) := by
      calc exp (ℓ - 2 * s) * (R + 1) ≤ exp (ℓ - 2 * s) * (2 * exp (0.6 * s)) := by
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le; linarith
        _ = 2 * exp (ℓ - 2 * s + 0.6 * s) := by rw [exp_add]; ring
        _ ≤ 2 * exp (ℓ + -(s / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact exp_le_exp.mpr (by linarith)
        _ = 2 * (A * exp (-(s / 2))) := by rw [exp_add, hAexp]
    have h2 : exp (ℓ - 2 * s) ≤ 2 * (A / (R + 1) * exp (-(s / 2))) := by
      rw [show 2 * (A / (R + 1) * exp (-(s / 2))) =
          2 * (A * exp (-(s / 2))) / (R + 1) by ring, le_div_iff₀ (by linarith)]
      exact h1
    linarith
  have hup := occ_le a r X hX1 hr1
  have hsum := sum_wtR_le X t hX0 ht0.le r (r + 1) 0 1 le_rfl
  have hsum' : ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p ≤ X ^ (-t) * E t r 0 := by
    convert hsum using 2
    rw [Nat.cast_one, one_div, Real.inv_rpow hX0.le, Real.rpow_neg hX0.le]
  have hlow := occ_ge a r X t hX1 ht0.le hr1
  have hc0 : (0 : ℝ) ≤ ((Str X 0 1 (r + 1)).card : ℝ) := Nat.cast_nonneg _
  have hmul : A * ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p ≤ A * (X ^ (-t) * E t r 0) :=
    mul_le_mul_of_nonneg_left hsum' hA0.le
  rw [show 6 * (A / (R + 1)) * exp (-(s / 2)) =
      2 * (A / (R + 1) * exp (-(s / 2))) + 4 * (A / (R + 1) * exp (-(s / 2))) by ring]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Proposition 10.** Uniformly for `2 ≤ r ≤ exp(0.6 √(log a))`,
`occ_a(r) = a/(r+1) · (1 + O(exp(-√(log a)/2)))`. -/
theorem occupancy : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ r : ℕ,
    2 ≤ r → log r ≤ 0.6 * √(log a) →
      |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤
        C * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) :=
  ⟨6, ⌈exp 4096⌉₊, occupancy_wide_explicit⟩

end PierceLengthMean
