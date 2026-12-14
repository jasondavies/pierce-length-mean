module

public import PierceRestart

/-!
# Centering at a junction gives the difference of the two residue laws
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {P S : Gate} {q : ℕ → ℂ}

theorem centered_sum (s : Finset ι) (f : ι → Bundle n B) :
    centered (∑ i ∈ s, f i) = ∑ i ∈ s, centered (f i) := by
  funext r
  simp only [centered,Finset.sum_apply,map_sum]

theorem centered_smul (c : ℂ) (f : Bundle n B) : centered (c • f) = c • centered f := by
  funext r
  simp only [centered,Pi.smul_apply,map_smul]

theorem centered_pin (r : Div n) (f : Space B) : centered (pin r f) = pin r (center B f) := by
  funext t
  rw [centered,pin,pin]
  split <;> simp

def diffBundle (hn : 0 < n) (B Y : ℕ) (u : Finset ℕ) :=
  pin (landed (rootDiv hn) u) (deltaWord B n Y u)

theorem centered_words (hn : 0 < n) (hb : 1 ≤ B) (hu : u ∈ words A Y) (hv : v ∈ words Y C)
    (P S : Gate) :
    ship n B v (fun m => S m v) (centered
      (ship n B u (fun m => P m u) (initialState hn B))) =
      if combineTests Y P S n (u ∪ v) then diffBundle hn B Y (u ∪ v) else 0 := by
  rw [ship_initial]
  simp only [separate_tests hu hv]
  by_cases h : P n u
  · rw [ite_eq_left h,centered_pin,ship_pin,landed_den,
      show residual (rootDiv hn) = n by simp [residual,rootDiv],diffBundle,
      landed_union _ (adjacent_disjoint hu hv),deltaWord,pair_center hn hb hu hv,
      word_uniform hn]
    simp only [h,true_and]
  rw [ite_eq_right h,show centered (0:Bundle n B) = 0 from by funext; simp [centered]]
  simp [h]

theorem batch_centered (hn : 0 < n) (hb : 1 ≤ B) (ha : 0 < A) (hy : A ≤ Y)
    (hc : Y ≤ C) (ω : Weight N) (q : ℕ → ℂ) (P S : Gate) :
    batch n B q ω Y C S (centered (batch n B q ω A Y P (initialState hn B))) =
    ∑ u ∈ acceptedSet A C n (combineTests Y P S), colour q ω A C u • diffBundle hn B Y u := by
  rw [batch_formula,batch_formula,centered_sum,acceptedSet,sum_filter,
    split_sum hy hc,sum_comm (s := words A Y)]
  refine sum_congr rfl fun v hv => ?_
  rw [map_sum,smul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [centered_smul,map_smul,smul_smul,mul_comm,colour_joint q ω ha hy hu hv,
    centered_words hn hb hu hv,smul_ite,smul_zero]

theorem difference_volume (hn : 0 < n) (B Y : ℕ) (z : WordTest) (K : Finset (Finset ℕ)) :
    volume (∑ u ∈ K, z u • diffBundle hn B Y u) = deltaCost B n Y K z := by
  rw [volume,deltaCost,← sum_coe_sort n.divisors]
  refine sum_congr rfl fun r _ => congrArg norm ?_
  rw [Finset.sum_apply,deltaSum,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [diffBundle,Pi.smul_apply,pin,smul_ite,smul_zero,← landed_start hn]
  simp only [Subtype.val_inj]

theorem centered_identity (hn : 0 < n) (hb : 1 ≤ B) (ha : 0 < A) (hy : A ≤ Y)
    (hc : Y ≤ C) (ω : Weight N) (q : ℕ → ℂ) (P S : Gate) :
    deltaCost B n Y (acceptedSet A C n (combineTests Y P S)) (colour q ω A C) =
      volume (batch n B q ω Y C S (centered (batch n B q ω A Y P (initialState hn B)))) := by
  rw [batch_centered hn hb ha hy hc ω q P S,difference_volume]


end

end Paper
end PierceResidues
