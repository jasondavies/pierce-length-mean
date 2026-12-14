module

public import PierceLocalSeries

/-!
# A mean-value bound for nonnegative multiplicative functions
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {m : ℕ} {c v₀ : ℝ} {F : ArithmeticFunction ℝ}

theorem split_multiplicative (hm : F.IsMultiplicative) (hn : 0 < n) :
    F n / n = ∏ p ∈ n.primeFactors, F (p^n.factorization p) / (p:ℝ)^n.factorization p := by
  rw [prod_div_distrib,real_factor_prod hn,hm.multiplicative_factorization _ hn.ne']
  simp only [Finsupp.prod,Nat.support_factorization]

theorem mean_euler (hm : F.IsMultiplicative) (hf : ∀ a, 0 ≤ F a)
    (hv : 0 ≤ v₀) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ∀ p : ℕ, p.Prime → F p ≤ v₀ + b / √(p:ℝ))
    (h₂ : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → F (p^k) ≤ c * ((k:ℝ)+1)^m)
    (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, F n / n ≤ (12 + 32*log X)^v₀ * exp (primeRemainder (b+higherTail c m)) := by
  let f (p k : ℕ) := F (p^k) / (p:ℝ)^k
  have h : ∀ p ∈ smallPrimes X, ∀ K : ℕ, ∑ k ∈ range (K+1), f p k ≤
      1 + primeCost v₀ (b+higherTail c m) p := by
    intro p hp
    have h := (mem_smallPrimes.mp hp).1
    refine series_bound (F := fun p k => F (p^k)) h hc hb hv ?_ ?_ (h₂ p h)
    · simp [hm]
    · simpa only [pow_one] using h₁ p h
  refine le_trans (le_of_eq (sum_congr rfl (fun _ hn =>
    split_multiplicative hm (mem_Icc.mp hn).1))) ?_
  have he := initial_euler X f (fun _ _ _ => div_nonneg (hf _) (by positivity))
    (fun p _ => by simp [f,hm]) _ h
  refine he.trans ((exp_le_exp.mpr (primeCost_sum hx hv
    (add_nonneg hb (higher_nonneg hc m)))).trans (le_of_eq ?_))
  have := log_natCast_nonneg X
  rw [exp_add,mul_comm v₀,Real.rpow_def_of_pos (by positivity : 0 < 12+32*log X)]

theorem mean_polynomial (hm : F.IsMultiplicative) (hf : ∀ a, 0 ≤ F a)
    (hv : 0 ≤ v₀) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ∀ p : ℕ, p.Prime → F p ≤ v₀ + b / √(p:ℝ))
    (h₂ : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → F (p^k) ≤ c * ((k:ℝ)+1)^m) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      ∑ n ∈ Icc 1 ⌊exp (10*T)⌋₊, F n / n ≤ K * T^v₀ := by
  let R := primeRemainder (b+higherTail c m)
  refine ⟨(332:ℝ)^v₀ * exp R,by positivity,?_⟩
  intro T ht
  have hx : 1 ≤ ⌊exp (10*T)⌋₊ :=
    Nat.le_floor (by simpa using one_le_exp (show 0 ≤ 10*T by positivity))
  have he : log (⌊exp (10*T)⌋₊:ℝ) ≤ 10*T :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hx)).mpr (Nat.floor_le (exp_pos _).le)
  rw [mul_right_comm,← Real.mul_rpow (by norm_num) (by positivity)]
  have := log_natCast_nonneg ⌊exp (10*T)⌋₊
  exact (mean_euler hm hf hv hb hc h₁ h₂ hx).trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) (by linarith) hv) (exp_pos ..).le)

def squaredWeight (B : ArithmeticFunction ℂ) : ArithmeticFunction ℝ :=
  ⟨fun a => ‖B a‖^2,by simp⟩

theorem squaredWeight_mult {B : ArithmeticFunction ℂ} (hm : B.IsMultiplicative) :
    (squaredWeight B).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · change ‖B 1‖^2 = 1
    simp [hm]
  · intro a b _ _ h
    change ‖B (a*b)‖^2 = ‖B a‖^2 * ‖B b‖^2
    rw [hm.map_mul_of_coprime h,norm_mul,mul_pow]

/-- The sharper form following (2.11), with arbitrary complex weights. -/
theorem multiplicative_moment {B : ArithmeticFunction ℂ} (hm : B.IsMultiplicative)
    (hv : 0 ≤ v₀) (hb : 0 ≤ b)
    (h₁ : ∀ p : ℕ, p.Prime → ‖B p - (v₀:ℂ)‖ ≤ b / √(p:ℝ))
    (h₂ : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖B (p^k)‖ ≤ c * ((k:ℝ)+1)^m) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      ∑ n ∈ Icc 1 ⌊exp (10*T)⌋₊, ‖B n‖^2 / n ≤ K * T^(v₀^2) := by
  refine mean_polynomial (squaredWeight_mult hm) (fun _ => sq_nonneg _) (sq_nonneg _)
    (show 0 ≤ 2*v₀*b+b^2 by positivity) (sq_nonneg c) (m := m*2) ?_ ?_
  · intro p hp
    have h : ‖B p‖ ≤ v₀ + b/√(p:ℝ) := by
      have h := norm_sub_norm_le (B p) (v₀:ℂ)
      rw [Complex.norm_of_nonneg hv] at h
      linarith [h₁ p hp]
    have hs : 1 ≤ √(p:ℝ) := by
      simpa using sqrt_le_sqrt (show (1:ℝ) ≤ p by exact_mod_cast hp.pos)
    have he : (b / √(p:ℝ))^2 ≤ b^2 / √(p:ℝ) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    calc
      _ = v₀^2 + 2*v₀*b/√(p:ℝ) + (b / √(p:ℝ))^2 := by ring
      _ ≤ v₀^2 + (2*v₀*b+b^2)/√(p:ℝ) := by rw [add_div,← add_assoc]; gcongr
  intro p hp k hk
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h₂ p hp k hk) 2

end

end Paper
end PierceResidues
