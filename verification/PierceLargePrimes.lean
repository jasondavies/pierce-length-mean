module

public import PierceOmega
public import PierceFixed

/-!
# Uniform estimates for eligible digits and divisors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {T ξ c b : ℝ} {a X n d : ℕ}

def primeCut (T : ℝ) := ⌊exp (0.1 * log T)⌋₊

def copyLimit (ξ T : ℝ) := ⌊ξ * T / log T⌋₊

def eligible (ξ T : ℝ) (d : ℕ) : Prop := copies (primeCut T) d ≤ copyLimit ξ T

theorem eligible_dvd (hn : 0 < n) (he : eligible ξ T n) (hd : d ∣ n) :
    eligible ξ T d := (copies_mono hn hd _).trans he

theorem sum_copies (he : eligible ξ T d) (Z : ℕ) :
    ∑ p ∈ Ioc (primeCut T) Z, d.factorization p ≤ copyLimit ξ T :=
  (copies_Ioc ..).trans he

theorem log_one_plus (ht : 1 ≤ T) : log (1 + T) ≤ 1 + log T := by
  refine (log_le_log (by positivity) (by linarith : 1 + T ≤ 2 * T)).trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem power_log (hc : 0 < c) (b : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * log T ≤ c * T := by
  have e : 0 < c/(|b|+1) := by positivity
  filter_upwards [log_slow e, eventually_ge_atTop 1] with T ht hp
  refine le_trans (mul_le_mul_of_nonneg_right (show b ≤ |b| + 1 by linarith [le_abs_self b])
      (log_nonneg hp)) ?_
  exact (le_div_iff₀' (by positivity : (0:ℝ) < |b|+1)).mp (by rwa [div_mul_eq_mul_div] at ht)

theorem slow_product (hc : 0 < c) (b : ℝ) :
    ∀ᶠ T : ℝ in atTop, exp (0.1*log T) * (b * log T) ≤ c * T := by
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually
    (exp_absorb (by norm_num : (0:ℝ) < 0.9) (b/c))] with T ht h
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, show 0.1 * log T + 0.9 * log T = log T by ring,
    exp_log (by positivity), mul_comm]

theorem prime_threshold : ∀ᶠ T : ℝ in atTop,
    2 * exp (0.05 * log T) ≤ primeCut T := by
  filter_upwards [tendsto_log_atTop.eventually (slow_constant
    (by norm_num : (0:ℝ) < 0.05) (log 3))] with T h
  have h1 : 3 ≤ exp (0.05 * log T) := (log_le_iff_le_exp (by norm_num)).mp h
  have h2 : exp (0.1 * log T) = exp (0.05 * log T) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have h3 : exp (0.1 * log T) < (primeCut T:ℝ) + 1 := Nat.lt_floor_add_one _
  nlinarith

theorem large_prime_cost (hξ : 0 < ξ) : ∀ᶠ T : ℝ in atTop,
    ∀ X : ℕ, 0 < X → log X ≤ T →
    ∑ a ∈ Icc 1 X with ¬eligible ξ T a, 1 / (a:ℝ) ≤ exp (-0.025*ξ*T) := by
  filter_upwards [prime_threshold, tendsto_log_atTop.eventually (eventually_ge_atTop
    (max 1 (log 44))), slow_product (show 0 < 0.025*ξ by positivity) 4, eventually_ge_atTop 1]
    with T ht h hs hT X hx hl
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  have h3 : 0 < log T := by linarith
  have he : 1 ≤ exp (0.05 * log T) := one_le_exp_iff.mpr (by positivity)
  simp only [eligible, not_le]
  refine (copies_tail hx he ht (copyLimit ξ T)).trans ?_
  rw [← exp_nat_mul, ← exp_sub, exp_le_exp]
  have ha : ξ*T ≤ ((copyLimit ξ T:ℝ)+1) * log T :=
    (div_le_iff₀ h3).mp (Nat.lt_floor_add_one _).le
  have hb : log (12 + 32 * log X) ≤ 2 * log T := by
    refine (log_le_log (by have := log_natCast_nonneg X; positivity)
      (by linarith : 12 + 32 * log X ≤ 44 * T)).trans ?_
    rw [log_mul (by norm_num) (by positivity)]
    linarith
  have hc : exp (0.05 * log T) ≤ exp (0.1 * log T) := exp_le_exp.mpr (by linarith)
  have hd := mul_le_mul hc hb (log_nonneg (by linarith [log_natCast_nonneg X] :
      1 ≤ 12 + 32 * log X)) (exp_pos _).le
  push_cast
  linarith

theorem eligible_cost (hξ : 0 < ξ) : ∀ᶠ T : ℝ in atTop,
    ∀ n : ℕ, 0 < n → log n ≤ T^50 →
      ((n.divisors.filter (eligible ξ T)).card:ℝ) ≤ exp (54*ξ*T) := by
  filter_upwards [slow_product hξ 52, eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop 2), slow_constant hξ 4]
    with T hs ht hL h4 n hn hl
  have h1 : log 2 ≤ 51 * log T := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : n.divisors.filter (eligible ξ T) = usable (primeCut T) (copyLimit ξ T) n := by
    ext; simp [eligible, usable]
  rw [eq]
  refine (usable_exp hn _ _ _ h1).trans (exp_le_exp.mpr ?_)
  have hp := log_natCast_nonneg n
  have h2 : log (2 * log n + 1) ≤ 52*log T := by
    have hh : 1 ≤ T^50 := one_le_pow₀ (by linarith)
    refine (log_le_log (by positivity) (by linarith : 2 * log n + 1 ≤ 3*T^50)).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h3 : 0 < log T := by linarith
  have hP : (primeCut T:ℝ)*log (2*log n+1) ≤ ξ*T :=
    le_trans (mul_le_mul (Nat.floor_le (exp_pos _).le) h2 (log_nonneg (by linarith))
      (by positivity)) hs
  have ha : (copyLimit ξ T:ℝ)*log T ≤ ξ*T :=
    (le_div_iff₀ h3).mp (Nat.floor_le (by positivity))
  have he : exp (-(51 * log T)) * log n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans ?_
    rw [exp_neg, inv_mul_le_iff₀ (by positivity), mul_one,
      show (51:ℝ) = (51:ℕ) by norm_num, exp_nat_mul, exp_log (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  linarith [mul_pos hξ (show 0 < T by linarith)]

end

end Paper
end PierceResidues
