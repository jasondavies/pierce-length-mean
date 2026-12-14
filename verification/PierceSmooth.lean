module

public import PierceLocalMean

/-!
# A tilted sum over the divisors of an arbitrary power of N
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X q k p t m S : ℕ}

def slope (t : ℕ) := exp (0.001 * log t) / t

theorem slope_zero (t : ℕ) : 0 ≤ slope t := div_nonneg (exp_pos _).le (by positivity)

theorem slope_mul {d : ℕ} (hd : 0 < d) (ht : 0 < t) :
    slope (d*t) = slope d * slope t := by
  rw [slope,slope,slope,Nat.cast_mul,log_mul (by positivity) (by positivity),
    mul_add,exp_add,div_mul_div_comm]

theorem slope_prod (ht : 0 < t) :
    slope t = ∏ p ∈ t.primeFactors, slope p ^ t.factorization p := by
  have eq : ∏ p ∈ t.primeFactors, (p:ℝ)^t.factorization p = t := real_factor_prod ht
  simp only [slope,div_pow, prod_div_distrib,eq,← exp_nat_mul, ← exp_sum]
  rw [← log_factor_sum ht,mul_sum]
  simp_rw [mul_left_comm (0.001:ℝ)]

theorem slope_small (hp : p.Prime) : slope p ≤ 3/4 := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : 0 < (p:ℝ) := by linarith
  have he : 0.5 ≤ log p :=
    le_trans (by linarith [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)] : (0.5:ℝ) ≤ log 2)
      (log_le_log (by norm_num) h1)
  rw [slope, ← exp_log hp' (x := (p:ℝ))]
  rw [log_exp,← exp_sub,← log_le_log_iff (by positivity) (by positivity),log_exp]
  linarith [one_sub_inv_le_log_of_pos (x := (3:ℝ)/4) (by norm_num)]

theorem geom_four {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ 3/4) (K : ℕ) :
    ∑ k ∈ range (K+1), x^k ≤ 1 + 4*x := by
  induction K with
  | zero => simp; linarith
  | succ K ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    nlinarith

theorem slope_rates (N : ℕ) :
    ∑ p ∈ N.primeFactors, 4 * slope p ≤ 8 * gcdRate N 0.001 := by
  rw [gcdRate,mul_sum]
  refine le_trans (sum_le_sum (g := fun p => 8 * (mangoldt p * slope p)) ?_)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (mangoldt_nonneg _) (slope_zero _))))
  · intro p hp
    have h1 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [mangoldt, ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    have he : 0.5 ≤ log p :=
      le_trans (by linarith [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)] : (0.5:ℝ) ≤ log 2)
        (log_le_log (by norm_num) h1)
    nlinarith [slope_zero p]
  · intro p hp
    exact Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2

theorem slope_sum (hn : 0 < N) (hx : 0 < X) :
    ∑ t ∈ (N^X).divisors, slope t ≤ exp (8 * gcdRate N 0.001) := by
  have hp : 0 < N^X := by positivity
  have hs : ∀ t ∈ (N^X).divisors, 0 < t ∧ t.primeFactors ⊆ N.primeFactors := by
    intro t ht
    refine ⟨Nat.pos_of_mem_divisors ht,?_⟩
    simpa only [Nat.primeFactors_pow _ hx.ne'] using
      Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ht) hp.ne'
  have h := euler_exp _ _ hs (fun p => (N^X).factorization p) (fun t ht p _ =>
    (Nat.factorization_le_iff_dvd (hs _ ht).1.ne' hp.ne' |>.mpr
      (Nat.dvd_of_mem_divisors ht)) p) (fun p j => slope p ^ j)
    (fun p _ _ => pow_nonneg (slope_zero p) _) (fun _ _ => pow_zero _) (fun p => 4*slope p)
    (fun p hh => geom_four (slope_zero p) (slope_small (Nat.prime_of_mem_primeFactors hh)) _)
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => slope_prod (hs t ht).1))
    (h.trans (exp_le_exp.mpr (slope_rates _)))

theorem sieve_tilt (ω : Weight N) (q : ℕ) (hn : 0 < N) (hx : 0 < X) :
    ∑ t ∈ (N^X).divisors, ‖sieveCoeff ω q t‖ * slope t ≤ exp (16 * gcdRate N 0.001) := by
  have h := slope_sum hn hx
  rw [show (16:ℝ) = 8+8 by norm_num, add_mul, exp_add]
  refine le_trans ?_ ((divisor_convolution (N^X) slope slope slope_zero slope_zero).trans
    (mul_self_le_mul_self (sum_nonneg fun _ _ => slope_zero _) h))
  refine sum_le_sum fun t ht => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (sieveCoeff_bound ω _ t) (slope_zero t)) ?_
  rw [tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => le_of_eq ?_
  have h1 := Nat.dvd_of_mem_divisors hb
  rw [← slope_mul (Nat.pos_of_mem_divisors hb) (quotient_pos (Nat.pos_of_mem_divisors ht) h1),
    Nat.mul_div_cancel' h1]

end

end Paper
end PierceResidues
