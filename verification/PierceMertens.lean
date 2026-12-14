module

public import PierceRegular
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Elementary prime sum estimates at real cutoffs
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {p : ℕ} {x : ℝ}

/-- The first estimate in (2.10), by including powers of primes. -/
theorem prime_log_sum (hx : 1 ≤ x) :
    ∑ p ∈ smallPrimes ⌊x⌋₊, log (p:ℝ) / p ≤ 2 * log x := by
  refine le_trans (le_of_eq (sum_congr rfl (g := fun p : ℕ => mangoldt p / p)
    (fun p hp => ?_))) ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
      div_nonneg (mangoldt_nonneg _) (by positivity))).trans (mangoldt_initial_real hx))
  rw [mangoldt,ArithmeticFunction.vonMangoldt_apply_prime (mem_smallPrimes.mp hp).1]

theorem geom_sharp (hx : 0 ≤ x) (hy : x ≤ 1/2) (K : ℕ) :
    ∑ k ∈ range (K+1), x^k ≤ 1 + (x+2*x^2) := by
  cases K with
  | zero => simp; positivity
  | succ K =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right (geom_double hx hy K) hx]

theorem harmonic_exp (X : ℕ) : ∑ n ∈ Icc 1 X, 1 / (n:ℝ) ≤
    exp ((∑ p ∈ smallPrimes X, 1 / (p:ℝ)) + 4) := by
  let f := fun (p k : ℕ) => (1 / (p:ℝ))^k
  let g := fun p : ℕ => 1 / (p:ℝ) + 2*(1 / (p:ℝ))^2
  have h := initial_euler X f (fun _ _ _ => by unfold f; positivity)
    (fun _ _ => pow_zero _) g (fun p hp => geom_sharp (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_smallPrimes.mp hp).1.two_le)))
  refine le_trans (le_of_eq (sum_congr rfl (fun n hn => ?_))) (h.trans (exp_le_exp.mpr ?_))
  · simp only [f,one_div,inv_pow,prod_inv_distrib,real_factor_prod (mem_Icc.mp hn).1]
  simp only [g,sum_add_distrib,div_pow,one_pow,← mul_sum]
  refine add_le_add_right ?_ _
  have he := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p:ℝ)^2) (filter_subset Nat.Prime (Icc 1 X))
    (fun _ _ _ => by positivity)).trans (inverse_square_tail le_rfl X)
  simp only [smallPrimes, Nat.cast_one, div_one] at he ⊢
  linarith

/-- The two-sided estimate in (2.10), for real x ≥ 3. -/
theorem mertens (hx : 3 ≤ x) :
    |(∑ p ∈ smallPrimes ⌊x⌋₊, 1 / (p:ℝ)) - log (log x)| ≤ 4 := by
  have hx' : 0 < x := by linarith
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx').mpr (by linarith [exp_one_lt_d9])
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  rw [abs_le]
  constructor
  · have he : log x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / (n:ℝ) := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
        using log_le_harmonic_floor x hx'.le
    linarith [(log_le_iff_le_exp (by linarith : 0 < log x)).mpr (he.trans (harmonic_exp _))]
  have hu := prime_harmonic h1 (S := smallPrimes ⌊x⌋₊) (fun _ h => mem_smallPrimes.mp h)
  have h2 := log_le_log (Nat.cast_pos.mpr h1) (Nat.floor_le hx'.le)
  refine sub_le_iff_le_add'.mpr (hu.trans ?_)
  rw [log_le_iff_le_exp (by have := log_natCast_nonneg ⌊x⌋₊; positivity),
    exp_add,exp_log (by linarith : 0 < log x)]
  have h3 : 44 ≤ exp 4 := by
    rw [show (4:ℝ) = 4 * 1 by norm_num,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (44:ℝ) ≤ 2.7182818283^4)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  linarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ log x)]

theorem prime_harmonic_divisors (hn : 0 < N) (h : 1 ≤ log (log N)) :
    ∑ p ∈ N.primeFactors, 1 / (p:ℝ) ≤ log (log (log N)) + log 28 := by
  have hl : 1 ≤ log N := by
    have he := log_natCast_nonneg N
    rcases he.eq_or_lt with e|e
    · rw [← e,log_zero] at h
      linarith
    exact (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans ((le_log_iff_exp_le e).mp h)
  rw [← exp_le_exp, exp_add, exp_log (by linarith : 0 < log (log N)), exp_log (by norm_num)]
  exact (smooth_primes hn (Subset.refl _)).trans (by linarith [harmonic_bound hn hl])

end

end Paper
end PierceResidues
