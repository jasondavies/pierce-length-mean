module

public import PierceExpansion
public import PierceRealLaw
public import PierceGridCoupling

/-!
# The literal digit record, last digit and independent word probability
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {m : ℕ}

theorem full_nonempty (hm : m ∈ full N) : fullWord N m ≠ [] := by
  rw [← List.length_pos_iff_ne_nil,(full_trace (mem_Icc.mp hm).2).2.2]
  exact len_pos _ (mem_Icc.mp hm).1

def lastDigit (N m : ℕ) :=
  if h : m ∈ full N then (fullWord N m).getLast (full_nonempty h) else 0

/-- Cutting the actual recurrence agrees with filtering its full list.
The cutoff may exceed N. -/
theorem below_cutoff (hx : 1 ≤ X) (hm : m ≤ N) :
    digits N X m = (fullWord N m).toFinset.filter (· < X) := by
  change digits N X m = (digits N (N+1) m).filter (· < X)
  rcases le_total X (N+1) with h|h
  · rw [digits_append N m h,(split_filters (mem_words.mpr (digits_subset hx hm))
      (open_cut_mem h (cut_grid hx hm).2.2.1)).1]
  have he : (cut N (N+1) m).2 = 0 := by
    have hh := (cut_grid (show 1 ≤ N+1 by omega) hm).2.2.1
    exact Nat.eq_zero_of_not_pos fun hg =>
      (Nat.lt_succ_self N).not_ge ((Nat.le_mul_of_pos_right _ hg).trans hh)
  rw [digits_append N m h,he,show digits N X 0 = ∅ by simp [digits,cut_zero],union_empty]
  exact (filter_eq_self.mpr (fun a ha =>
    ((mem_Ico.mp (digits_subset (show 1 ≤ N+1 by omega) hm ha)).2.trans_le h))).symm

theorem lastDigit_iff (hx : 1 ≤ X) (hm : m ∈ full N) :
    (cut N X m).2 = 0 ↔ lastDigit N m < X := by
  have hp := (mem_Icc.mp hm).2
  have hs := valid_sorted (full_trace hp).1
  rw [last_below hx hp,below_cutoff hx hp,← (full_trace hp).2.2,
    ← List.toFinset_card_of_nodup hs.nodup,card_filter_eq_iff,lastDigit,dite_eq_left hm]
  constructor
  · exact fun h => h _ (List.mem_toFinset.mpr (List.getLast_mem _))
  intro h a ha
  exact hs.sortedLE.pairwise.rel_getLast (List.mem_toFinset.mp ha) |>.trans_lt h

/-- Probability of taking exactly the prescribed subset of [A,X) by
independent inclusion with probabilities 1/(a+1). -/
def independentWord (A X : ℕ) (u : Finset ℕ) :=
  ∏ a ∈ Ico A X, if a ∈ u then (1:ℝ)/(a+1) else 1-1/(a+1:ℝ)

theorem independent_mass (ha : 1 ≤ A) (hx : A ≤ X) (hu : u ∈ words A X) :
    independentWord A X u = mass A X u := by
  calc
    _ = ∏ a ∈ Ico A X, ((((a:ℝ)+1)/a)⁻¹ * (if a ∈ u then (a:ℝ)⁻¹ else 1)) := by
      refine prod_congr rfl fun a h => ?_
      have h1 : 1 ≤ a := ha.trans (mem_Ico.mp h).1
      split <;> field_simp
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_inv_distrib,telescope ha hx,prod_ite_mem,
        inter_eq_right.mpr (mem_words.mp hu),prod_inv_distrib,mass,product,Nat.cast_prod,inv_div]
      ring

theorem real_independent (ha : 1 ≤ A) (hx : A ≤ X) (hu : u ∈ words A X) :
    (A:ℝ)*MeasureTheory.volume.real (realCylinder X (listed u)) = independentWord A X u :=
  (real_law ha hx hu).trans (independent_mass ha hx hu).symm

end

end Paper
end PierceResidues
