module

public import PierceBinCut

/-!
# Counting the digits in exceptional bins at the actual entering denominators
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem word_parts (ha : A ≤ Y) (hy : Y ≤ C) (hw : u ∈ words A C) :
    ∃ s ∈ words A Y, ∃ t ∈ words Y C, u = s ∪ t := by
  refine ⟨u ∩ Ico A Y,mem_words.mpr (inter_subset_right ..),
    u ∩ Ico Y C,mem_words.mpr (inter_subset_right ..),?_⟩
  rw [← inter_union_distrib_left,Ico_union_Ico_eq_Ico ha hy,inter_eq_left.mpr (mem_words.mp hw)]

namespace Tiling

variable {J : Slot ξ T} (P : Tiling D ξ T A C)

theorem first_split (h : A < C) :
    ∃ (J : Slot ξ T) (hj : J ∈ P.bins), A = J.Y ∧ P.bins = {J} ∪ (P.back hj).bins := by
  obtain ⟨J,hj,ha⟩ := P.cover A (mem_Ico.mpr ⟨le_rfl,h⟩)
  have e := (P.inside _ hj).1.antisymm (mem_Ico.mp ha).1
  refine ⟨J,hj,e,?_⟩
  ext K
  simp only [back,mem_union,mem_singleton,mem_filter]
  constructor
  · intro hk
    obtain h|h := (e ▸ (P.inside _ hk).1 : J.Y ≤ K.Y).eq_or_lt
    · exact Or.inl (P.endpoint_eq hk hj h.symm)
    · exact Or.inr ⟨hk,h⟩
  rintro (rfl|⟨h,_⟩) <;> assumption

theorem bins_induction (F : ∀ (a : ℕ), Tiling D ξ T a C → Prop)
    (base : ∀ U : Tiling D ξ T C C, U.bins = ∅ → F C U)
    (step : ∀ (J : Slot ξ T) (hc hn) (U : Tiling D ξ T J.R C),
      F J.R U → F J.Y ((singleton D J hc hn).glue U)) :
    F A P := by
  suffices h : ∀ i a : ℕ, C-a = i → ∀ U : Tiling D ξ T a C, F a U from h _ A rfl P
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro a hi U
    rcases U.order.eq_or_lt with rfl|h
    · apply base
      exact eq_empty_of_forall_notMem fun J hj => by
        have h := U.inside _ hj
        exact J.order.not_ge (h.2.trans h.1)
    obtain ⟨J,hj,rfl',he⟩ := U.first_split h
    subst a
    have he' : U = (U.middle hj).glue (U.back hj) := bins_ext he
    have hl := J.order
    rw [he']
    exact step J _ _ _ (ih _ (show C-J.R < i by omega) _ rfl _)

def charge (J : Slot ξ T) (m : ℕ) (u : Finset ℕ) :=
  if ordinary ξ T (after m (u.filter (· < J.Y))) (u ∩ J.all) then 0 else (u ∩ J.all).card

def score (m : ℕ) (u : Finset ℕ) := ∑ J ∈ P.bins, charge J m u

theorem charge_left (_hu : u ∈ words A Y) (hv : v ∈ words Y C) (m : ℕ)
    (hj : J.all ⊆ Ico A Y) : charge J m (u ∪ v) = charge J m u := by
  have hd := adjacent_disjoint (mem_words.mpr hj) hv
  have hl := (mem_Ico.mp (hj (mem_Ico.mpr ⟨le_rfl,J.order⟩))).2
  rw [charge,charge,before_left hv hl,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hd.symm,union_empty]

theorem charge_right (hu : u ∈ words A Y) (hv : v ∈ words Y C) (hn : 0 < n)
    (hj : J.all ⊆ Ico Y C) : charge J n (u ∪ v) = charge J (after n u) v := by
  have hd := adjacent_disjoint hu (mem_words.mpr hj)
  have hl := (mem_Ico.mp (hj (mem_Ico.mpr ⟨le_rfl,J.order⟩))).1
  rw [charge,charge,before_right hu hl,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hd,empty_union,after_join hn]
  exact (adjacent_disjoint hu hv).mono_right (filter_subset ..)

theorem score_single (J : Slot ξ T) (hc hn) (m : ℕ) (hu : u ∈ words J.Y J.R) :
    (singleton D J hc hn).score m u = if ordinary ξ T m u then 0 else u.card := by
  have he : u.filter (· < J.Y) = ∅ := filter_eq_empty_iff.mpr fun _ h =>
    (mem_Ico.mp (mem_words.mp hu h)).1.not_gt
  rw [score,singleton,sum_singleton,charge,he,after_empty,Slot.all,inter_eq_left.mpr (mem_words.mp hu)]

theorem score_joint (P : Tiling D ξ T A Y) (U : Tiling D ξ T Y C)
    (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    (P.glue U).score n (u ∪ v) = P.score n u + U.score (after n u) v := by
  rw [score,glue,sum_union (P.apart U)]
  exact congrArg₂ Nat.add (sum_congr rfl fun _ h => charge_left hu hv _ (P.sub h))
    (sum_congr rfl fun _ h => charge_right hu hv hn (U.sub h))

end Tiling


end

end Paper
end PierceResidues
