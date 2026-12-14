module

public import PierceMajor
public import Mathlib.Analysis.PSeries

/-!
# Prime power contributions to the squared majorant
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {n d p k i j : ℕ}

def profileTerm (p k : ℕ) := profile 2 (p^k)^2 / (p:ℝ)^k

def profileSeries (k : ℕ) := 25 * ((k:ℝ)+3)^4 * ((1:ℝ)/2)^k

def profileTail := ∑' k, profileSeries k

theorem profileSeries_nonneg (k : ℕ) : 0 ≤ profileSeries k := by unfold profileSeries; positivity

theorem profileTail_nonneg : 0 ≤ profileTail := tsum_nonneg profileSeries_nonneg

theorem profileSeries_sum : Summable profileSeries := by
  have hh := (summable_pow_mul_geometric_of_norm_lt_one 4
    (by norm_num : ‖(1:ℝ)/2‖ < 1)).comp_injective
      (show Function.Injective (fun k : ℕ => k+3) from fun _ _ e => Nat.add_right_cancel e)
  refine (hh.mul_left 200).congr ?_
  intro k
  simp only [Function.comp_apply,profileSeries,Nat.cast_add,Nat.cast_ofNat,pow_add]
  ring

theorem profile_higher (hp : p.Prime) (k : ℕ) :
    profileTerm p (k+2) ≤ profileSeries k / (p:ℝ)^2 := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  unfold profileTerm
  rw [pow_add (p:ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := pow_le_pow_left₀ (profile_nonneg ..) (profile_pow hp 2 (k+2)) 2
  refine le_trans (div_le_div₀ (sq_nonneg _) h (by positivity : 0 < (2:ℝ)^k) (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 2) hp' k)) ?_
  simp only [Nat.cast_add,Nat.cast_ofNat,profileSeries]
  exact le_of_eq (by rw [div_pow]; ring)

theorem sqrt_split (hp : p.Prime) :
    (p:ℝ)^(1+1/2:ℝ) = (p:ℝ) * √(p:ℝ) ∧ (p:ℝ)^(1+1/2:ℝ) ≤ (p:ℝ)^2 := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  rw [rpow_add (by positivity),rpow_one,Real.sqrt_eq_rpow]
  refine ⟨rfl,?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (by simpa using rpow_le_rpow_of_exponent_le hp' (by norm_num : (1:ℝ)/2 ≤ 1)) (by positivity)

theorem profile_first (hp : p.Prime) :
    profileTerm p 1 ≤ 9 / (p:ℝ) + 40 / (p:ℝ)^(1+1/2:ℝ) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h2 := Real.sq_sqrt hp'.le
  rw [profileTerm,pow_one,pow_one,profile_prime hp]
  have he : (3+4 / √(p:ℝ))^2 / p = 9 / (p:ℝ) + 24 / (p:ℝ)^(1+1/2:ℝ)
      + 16 / (p:ℝ)^2 := by
    rw [(sqrt_split hp).1]
    field_simp
    linear_combination -16 * h2
  rw [he,add_assoc]
  exact add_le_add_right ((add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (sqrt_split hp).2)).trans (le_of_eq (by ring))) _

def premium (p : ℕ) := 9 / (p:ℝ) + (40 + profileTail) / (p:ℝ)^(1+1/2:ℝ)

theorem premium_nonneg (p : ℕ) : 0 ≤ premium p := by
  have := profileTail_nonneg
  unfold premium
  positivity

theorem profileTerm_zero (p : ℕ) : profileTerm p 0 = 1 := by
  simp only [profileTerm,pow_zero,profile_one,one_pow,div_one]

theorem premium_bound (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ range (K+1), profileTerm p k ≤ 1 + premium p := by
  rcases K with _|K
  · simp [profileTerm_zero,premium_nonneg]
  rw [sum_range_succ',profileTerm_zero,add_comm,sum_range_succ',add_comm _ (profileTerm p _)]
  refine add_le_add_right ((add_le_add (profile_first hp)
    (sum_le_sum fun k _ => profile_higher hp k)).trans ?_) _
  rw [← sum_div]
  have hh : ∑ k ∈ range K, profileSeries k ≤ profileTail :=
    profileSeries_sum.sum_le_tsum _ (fun _ _ => profileSeries_nonneg _)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  exact (add_le_add_right (div_le_div₀ profileTail_nonneg hh (by positivity) (sqrt_split hp).2) _).trans (le_of_eq (by unfold premium; ring))

end

end Paper
end PierceResidues
