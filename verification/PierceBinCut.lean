module

public import PierceLaterEst

/-!
# Cutting a tiling immediately before and after one bin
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

variable (P : Tiling D ξ T A C) {J K : Slot ξ T}

theorem left_end (hj : J ∈ P.bins) (hk : K ∈ P.bins) (h : J.Y < K.Y) : J.R ≤ K.Y := by
  by_contra! e
  have hn : J ≠ K := fun he => h.ne (congrArg Slot.Y he)
  exact disjoint_left.mp (P.sep hj hk hn) (mem_Ico.mpr ⟨h.le,e⟩)
    (mem_Ico.mpr ⟨le_rfl,K.order⟩)

theorem endpoint_eq (hj : J ∈ P.bins) (hk : K ∈ P.bins) (h : J.Y = K.Y) : J = K := by
  by_contra hn
  exact disjoint_left.mp (P.sep hj hk hn) (mem_Ico.mpr ⟨h.le,h.symm ▸ J.order⟩)
    (mem_Ico.mpr ⟨le_rfl,K.order⟩)

def front (hj : J ∈ P.bins) : Tiling D ξ T A J.Y where
  pos := P.pos
  order := (P.inside _ hj).1
  top := (log_le_log (Nat.cast_pos.mpr J.pos) (Nat.cast_le.mpr J.order.le)).trans J.stop
  bins := P.bins.filter (fun K => K.Y < J.Y)
  inside K hk := ⟨(P.inside _ (mem_filter.mp hk).1).1,
    P.left_end (mem_filter.mp hk).1 hj (mem_filter.mp hk).2⟩
  sep := fun _ ha _ hb => P.sep (mem_filter.mp ha).1 (mem_filter.mp hb).1
  cover a ha := by
    obtain ⟨K,hk,ha'⟩ := P.cover _ (Ico_subset_Ico le_rfl (J.order.le.trans (P.inside _ hj).2) ha)
    exact ⟨K,mem_filter.mpr ⟨hk,(mem_Ico.mp ha').1.trans_lt (mem_Ico.mp ha).2⟩,ha'⟩
  cell _ hk := P.cell _ (mem_filter.mp hk).1
  narrow _ hk := P.narrow _ (mem_filter.mp hk).1

def back (hj : J ∈ P.bins) : Tiling D ξ T J.R C where
  pos := J.pos.trans J.order
  order := (P.inside _ hj).2
  top := P.top
  bins := P.bins.filter (fun K => J.Y < K.Y)
  inside K hk := ⟨P.left_end hj (mem_filter.mp hk).1 (mem_filter.mp hk).2,
    (P.inside _ (mem_filter.mp hk).1).2⟩
  sep := fun _ ha _ hb => P.sep (mem_filter.mp ha).1 (mem_filter.mp hb).1
  cover a ha := by
    obtain ⟨K,hk,ha'⟩ := P.cover _ (Ico_subset_Ico ((P.inside _ hj).1.trans J.order.le) le_rfl ha)
    have h : J.Y < K.Y := by
      obtain h|h|h := lt_trichotomy J.Y K.Y
      · exact h
      · obtain rfl := P.endpoint_eq hj hk h
        exact ((mem_Ico.mp ha').2.not_ge (mem_Ico.mp ha).1).elim
      · exact ((mem_Ico.mp ha').2.not_ge ((P.left_end hk hj h).trans
          (J.order.le.trans (mem_Ico.mp ha).1))).elim
    exact ⟨K,mem_filter.mpr ⟨hk,h⟩,ha'⟩
  cell _ hk := P.cell _ (mem_filter.mp hk).1
  narrow _ hk := P.narrow _ (mem_filter.mp hk).1

def middle (hj : J ∈ P.bins) : Tiling D ξ T J.Y J.R :=
  singleton D J (P.cell J hj) (P.narrow J hj)

theorem bins_ext {P U : Tiling D ξ T A C} (he : P.bins = U.bins) : P = U := by
  cases P
  cases U
  congr

theorem bisect (hj : J ∈ P.bins) :
    P = (P.front hj).glue ((P.middle hj).glue (P.back hj)) := by
  apply bins_ext
  ext K
  simp only [glue,front,middle,back,singleton,mem_union,mem_filter,mem_singleton]
  constructor
  · intro hk
    obtain h|h|h := lt_trichotomy K.Y J.Y
    · exact Or.inl ⟨hk,h⟩
    · exact Or.inr (Or.inl (P.endpoint_eq hk hj h))
    · exact Or.inr (Or.inr ⟨hk,h⟩)
  rintro (⟨h,_⟩|rfl|⟨h,_⟩) <;> assumption

end Tiling


end

end Paper
end PierceResidues
