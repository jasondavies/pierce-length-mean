module

public import PierceRare

/-!
# Probability of rejecting a run of bins on a single scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem prob_inside (ha : 0 < A) (hy : A ≤ Y) (hr : Y ≤ R) (hc : R ≤ C)
    (p : Finset ℕ → Prop) : prob A C (fun u => p (u ∩ Ico Y R)) = prob Y R p := by
  have h : Ico Y R ⊆ Ico Y C := Ico_subset_Ico le_rfl hc
  rw [← prob_left (ha.trans_le hy) hr hc,← prob_right ha hy (hr.trans hc)]
  simp only [inter_assoc,inter_eq_right.mpr h]

theorem prob_any (s : Finset ι) (p : ι → Finset ℕ → Prop) (A C : ℕ) :
    prob A C (fun u => ∃ i ∈ s, p i u) ≤ ∑ i ∈ s, prob A C (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    simp only [exists_mem_insert]
    exact (prob_union ..).trans (add_le_add le_rfl ih)

namespace Tiling

variable (P : Tiling D ξ T A C)

theorem dirty (hd : n ∣ N) (hu : u ∈ words A C) (h : ¬P.clean n u) :
    ∃ J ∈ P.bins, rare N J (u ∩ J.all) := by
  by_contra! he
  have h0 (a : ℕ) (ha : a ∈ u) : ¬badDigit N ξ T a := by
    obtain ⟨J,hj,hb⟩ := P.cover _ (mem_words.mp hu ha)
    exact fun h => he _ hj (Or.inr ⟨a,hb,mem_inter.mpr ⟨ha,hb⟩,h⟩)
  apply h
  constructor
  · intro J hj
    exact ⟨Nat.le_of_not_gt (fun hx => he _ hj (Or.inl hx)),fun a ha =>
      of_not_not fun hx => h0 _ (mem_inter.mp ha).1 (Or.inl hx)⟩
  · intro a ha
    have hp : 0 < a := P.pos.trans_le (mem_Ico.mp (mem_words.mp hu ha)).1
    refine le_trans (log_dvd (Nat.gcd_pos_of_pos_right _ hp)
      (Nat.dvd_gcd (((Nat.gcd_dvd_left ..).trans (after_dvd ..)).trans hd) (Nat.gcd_dvd_right ..))) ?_
    exact not_lt.mp fun hx => h0 _ ha (Or.inr hx)

theorem clean_loss (s : BinScale N ξ T) (hd : n ∣ N) :
    prob A C (fun u => ¬P.clean n u) ≤ growth T (-5*nu ξ) := by
  refine (prob_mono (fun _ hu => P.dirty hd hu)).trans
    ((prob_any P.bins (fun J u => rare N J (u ∩ J.all)) A C).trans
      (le_trans ?_ (P.total_rare s)))
  refine sum_le_sum fun J hj => ?_
  unfold Slot.all
  rw [prob_inside P.pos (P.inside _ hj).1 J.order.le (P.inside _ hj).2,prob_eq]
  exact sum_le_sum fun _ _ => le_mul_of_one_le_right (mass_nonneg ..)
    (one_le_pow₀ (growth_one s.time.le (nu_pos s.toTiny).le))

end Tiling


end

end Paper
end PierceResidues
