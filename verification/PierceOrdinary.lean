module

public import PierceScore

/-!
# Equivalence between zero exceptional count and the ordered operator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


namespace Tiling

variable (P : Tiling D ξ T A C)

theorem clean_joint (P : Tiling D ξ T A Y) (U : Tiling D ξ T Y C)
    (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    (P.glue U).clean n (u ∪ v) ↔ P.clean n u ∧ U.clean (after n u) v := by
  have hg : (P.glue U).good (u ∪ v) ↔ P.good u ∧ U.good v := by
    rw [good,glue,forall_mem_union,good,good]
    refine and_congr (forall_congr' fun J => forall_congr' fun hj => ?_)
      (forall_congr' fun J => forall_congr' fun hj => ?_)
    · have hd := adjacent_disjoint (mem_words.mpr (P.sub hj)) hv
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd.symm,union_empty]
    · have hd := adjacent_disjoint hu (mem_words.mpr (U.sub hj))
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union]
  simp only [clean,hg,caps_union ξ T hn hu hv]
  tauto

theorem clean_single (J : Slot ξ T) (hc hn) (m : ℕ) (hu : u ∈ words J.Y J.R) :
    (singleton D J hc hn).clean m u ↔ ordinary ξ T m u := by
  simp [clean,good,singleton,ordinary,Slot.all,inter_eq_left.mpr (mem_words.mp hu)]

theorem score_info (hn : 0 < n) (hu : u ∈ words A C) :
    (P.score n u = 0 ↔ P.clean n u) ∧ P.score n u ≤ u.card := by
  revert n u
  apply P.bins_induction (fun a U => ∀ {n u}, 0 < n → u ∈ words a C →
    (U.score n u = 0 ↔ U.clean n u) ∧ U.score n u ≤ u.card)
  · intro U h n u _ hu
    have he : u = ∅ := by simpa [words] using hu
    subst u
    simp [score,h,clean,good,caps_empty]
  intro J hc hh U ih n u hn hu
  obtain ⟨s,hs,t,ht,rfl⟩ := word_parts J.order.le U.order hu
  obtain ⟨he,hl⟩ := ih (after_pos hn s) ht
  rw [score_joint _ _ hn hs ht,score_single _ _ _ n hs,clean_joint _ _ hn hs ht,
    clean_single _ _ _ n hs,card_union_of_disjoint (adjacent_disjoint hs ht),Nat.add_eq_zero_iff,he]
  by_cases h : ordinary ξ T n s
  · simp only [h,ite_true,true_and,zero_add,iff_self,true_and]
    exact hl.trans (Nat.le_add_left ..)
  have h0 : s.card ≠ 0 := by
    intro h0
    rw [card_eq_zero.mp h0] at h
    exact h (ordinary_empty ..)
  simp only [h,ite_false,h0,false_and,iff_self,true_and]
  exact Nat.add_le_add_left hl _

theorem clean_iff (hn : 0 < n) (hu : u ∈ words A C) :
    P.clean n u ↔ ∀ J ∈ P.bins, charge J n u = 0 := by
  rw [← (P.score_info hn hu).1,score,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

end Tiling


end

end Paper
end PierceResidues
