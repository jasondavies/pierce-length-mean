module

public import PiercePolynomial

/-!
# Uniform and mean bounds for divisor powers
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def tauWeight (b : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else tau n ^ b,by simp⟩

theorem tauWeight_val (hn : 0 < n) (b : ℝ) : tauWeight b n = tau n ^ b := ite_eq_right hn.ne'

theorem tauWeight_mult (b : ℝ) : (tauWeight b).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [tauWeight_val Nat.one_pos,tau],?_⟩
  intro a d ha hd h
  rw [tauWeight_val (Nat.pos_of_ne_zero (mul_ne_zero ha hd)),
    tauWeight_val (Nat.pos_of_ne_zero ha),tauWeight_val (Nat.pos_of_ne_zero hd),
    tau_mul h,Real.mul_rpow (tau_nonneg _) (tau_nonneg _)]

/-- The first part of (2.11), with the power of T explicit. -/
theorem divisor_power_mean (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      ∑ n ∈ Icc 1 ⌊exp (10*T)⌋₊, tau n ^ b / n ≤ K * T^((2:ℝ)^b) := by
  have hf : ∀ n, 0 ≤ tauWeight b n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    rw [tauWeight_val hn]
    exact rpow_nonneg (tau_nonneg _) _
  have h₁ : ∀ p : ℕ, p.Prime → tauWeight b p ≤ (2:ℝ)^b + 0 / √(p:ℝ) := by
    intro p hp
    have h := tau_prime_pow hp 1
    norm_num at h
    rw [tauWeight_val hp.pos,h,zero_div,add_zero]
  have h₂ : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k →
      tauWeight b (p^k) ≤ 1 * ((k:ℝ)+1)^⌈b⌉₊ := by
    intro p hp k _
    rw [tauWeight_val (pow_pos hp.pos _),tau_prime_pow hp,one_mul,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)
  obtain ⟨K,hk,h⟩ := mean_polynomial (tauWeight_mult b) hf (by positivity) le_rfl zero_le_one h₁ h₂
  refine ⟨K,hk,fun T ht => le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) (h T ht)⟩
  rw [tauWeight_val (mem_Icc.mp hn).1]

theorem small_prime_charge :
    ∀ᶠ T : ℝ in atTop, √T * log (20*T+1) ≤ T / log T := by
  filter_upwards [eventually_ge_atTop 21,tendsto_log_atTop.eventually
    (exp_absorb (by norm_num : (0:ℝ) < 1/4) 2)] with T ht he
  have hp : 0 < T := by linarith
  have hl : 0 < log T := log_pos (by linarith)
  have hx : log (20*T+1) ≤ 2*log T := by
    have h := log_le_log (by positivity : 0 < 20*T+1)
      (show 20*T+1 ≤ T^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hy : (2*log T)^2 ≤ √T := by
    refine (pow_le_pow_left₀ (by positivity) he 2).trans (le_of_eq ?_)
    rw [sq,← exp_add,← log_injOn_pos.eq_iff (exp_pos _) (sqrt_pos_of_pos hp),
      log_exp,log_sqrt hp.le]
    ring
  rw [le_div_iff₀ hl,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (show log (20*T+1)*log T ≤ √T from le_trans
      (mul_le_mul_of_nonneg_right hx hl.le) (by nlinarith)) (sqrt_nonneg T)).trans ?_
  rw [mul_self_sqrt hp.le]

/-- The second part of (2.11). -/
theorem divisor_maximum : ∀ᶠ T : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ exp (10*T) →
    tau d ≤ exp (21*T/log T) := by
  filter_upwards [eventually_gt_atTop 1,small_prime_charge] with T ht he d hd hl
  have hp : 0 < T := by linarith
  have ht' : 1 < √T := by simpa using sqrt_lt_sqrt zero_le_one ht
  have hl' := (log_le_iff_le_exp (Nat.cast_pos.mpr hd)).mpr hl
  have hm : log (2*log d+1) ≤ log (20*T+1) :=
    log_le_log (by have := log_natCast_nonneg d; positivity) (by linarith)
  rw [← log_le_iff_le_exp (tau_pos hd)]
  refine (log_tau_bound hd ht').trans ?_
  rw [log_sqrt hp.le]
  have hg := log_pos ht
  refine (add_le_add ((mul_le_mul_of_nonneg_left hm (sqrt_nonneg _)).trans he)
    (div_le_div_of_nonneg_right hl' (by positivity : 0 ≤ log T / 2))).trans ?_
  exact le_of_eq (by ring)

end

end Paper
end PierceResidues
