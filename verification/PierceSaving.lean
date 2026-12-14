module

public import PierceCutCounts

/-!
# Absorbing the count choices in the savings at a positive exceptional count
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {i k l : ℕ}

theorem Scale.polynomial (s : Scale ξ T) : T^100 ≤ growth T (gamma ξ) := by
  rw [growth,← log_le_iff_le_exp (by have := s.time; positivity),log_pow]
  exact_mod_cast s.room

theorem Scale.allowance (s : Scale ξ T) (h : (j:ℝ) ≤ T^20) :
    ((j:ℝ)+1)^2 * (1+T) ≤ growth T (gamma ξ) := by
  have ht : 1 ≤ T := by linarith [s.large]
  have he : 1+T ≤ T^2 := by nlinarith [s.large]
  have hj : (j:ℝ)+1 ≤ T^21 := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ ht (n := 20),s.large]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hj 2) he
    (by linarith) (sq_nonneg _)) ?_
  rw [← pow_mul,← pow_add]
  exact (pow_le_pow_right₀ ht (by decide : 21*2+2 ≤ 100)).trans s.polynomial

theorem Scale.count_choices (s : Scale ξ T) (h : (j:ℝ) ≤ T^20) :
    ((j:ℝ)+1)^2 ≤ growth T (gamma ξ) :=
  (le_mul_of_one_le_right (sq_nonneg _) (by linarith [s.time] : 1 ≤ 1+T)).trans (s.allowance h)

def runPrice (ξ T : ℝ) (k : ℕ) := exp (100*ξ*T + T*(k:ℝ))

theorem runPrice_pos (ξ T : ℝ) (k : ℕ) : 0 < runPrice ξ T k := exp_pos _

theorem Scale.save (s : Scale ξ T) (hl : 0 < l) (hk : l ≤ k) :
    runPrice ξ T (k-l) * exp ((l:ℝ)*T/2) * growth T (100*ξ) ≤
      growth T (-gamma ξ) * runPrice ξ T k := by
  simp only [runPrice,growth,← exp_add,exp_le_exp,Nat.cast_sub hk]
  have h1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have h2 : gamma ξ + 100*ξ ≤ 1/2 := by linarith [s.sizes.1,s.sizes.2,s.small]
  linarith [mul_le_mul_of_nonneg_right h2 s.time.le,mul_le_mul_of_nonneg_right h1 s.time.le]

theorem Tiling.sum_ways (P : Tiling D ξ T A C) (s : Scale ξ T)
    (h : (j:ℝ) ≤ T^20) (k : ℕ) {E : ℝ} (he : 0 ≤ E) :
    ∑ J ∈ P.bins, ∑ _p ∈ ways k j, binMass J.Y J.R * (growth T (-gamma ξ)*E) ≤ E := by
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  have h1 : ((ways k j).card:ℝ) ≤ ((j:ℝ)+1)^2 := by exact_mod_cast ways_card k j
  have h2 : (∑ J ∈ P.bins, binMass J.Y J.R) ≥ 0 := sum_nonneg fun J _ => J.mass_pos.le
  have hh := (mul_le_mul h1 P.mass_sum h2 (sq_nonneg _)).trans (s.allowance h)
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right hh (mul_nonneg (growth_pos ..).le he)) ?_
  rw [← mul_assoc,growth_mul,add_neg_cancel,growth_zero,one_mul]


end

end Paper
end PierceResidues
