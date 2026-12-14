module

public import PiercePartition

/-!
# Splitting at the first bin with positive exceptional count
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

variable (P : Tiling D ξ T A C) {J K : Slot ξ T} {k : ℕ}

def exactScore (k : ℕ) : Gate := fun n u => P.score n u = k

def firstBad (J : Slot ξ T) (n : ℕ) (u : Finset ℕ) :=
  (∀ K ∈ P.bins, K.Y < J.Y → charge K n u = 0) ∧ 0 < charge J n u

theorem firstBad_unique (hj : J ∈ P.bins) (hk : K ∈ P.bins)
    (h : P.firstBad J n u) (g : P.firstBad K n u) : J = K := by
  apply P.endpoint_eq hj hk
  exact le_antisymm (not_lt.mp fun he => g.2.ne' (h.1 K hk he))
    (not_lt.mp fun he => h.2.ne' (g.1 J hj he))

theorem firstBad_exists (h : 0 < P.score n u) : ∃ J ∈ P.bins, P.firstBad J n u := by
  let s := P.bins.filter (fun J => 0 < charge J n u)
  have hs : s.Nonempty := by
    by_contra he
    exact h.ne' (sum_eq_zero fun J hj => Nat.eq_zero_of_not_pos fun hx =>
      he ⟨J,mem_filter.mpr ⟨hj,hx⟩⟩)
  obtain ⟨J,hj,hmin⟩ := exists_min_image s Slot.Y hs
  exact ⟨J,(mem_filter.mp hj).1,(fun K hk he => Nat.eq_zero_of_not_pos fun hx =>
    he.not_ge (hmin K (mem_filter.mpr ⟨hk,hx⟩))),(mem_filter.mp hj).2⟩

def mark (k j : ℕ) (J : Slot ξ T) : Gate :=
  fun n u => atCount (P.exactScore k) j n u ∧ P.firstBad J n u

theorem mark_unique (hk : 0 < k) (j n : ℕ) :
    UniquePart P.bins (P.mark k j) (atCount (P.exactScore k) j) n A C := by
  intro m _ _ u _
  refine ⟨fun _ _ h => h.1,fun h => ?_⟩
  have he : P.score m u = k := h.2
  obtain ⟨J,hj,hf⟩ := P.firstBad_exists (he.symm ▸ hk)
  exact ⟨J,⟨hj,h,hf⟩,fun K g => P.firstBad_unique g.1 hj g.2.2 hf⟩

theorem charge_here (hv : v ∈ words J.Y J.R) (n : ℕ) :
    charge J n v = if ordinary ξ T n v then 0 else v.card := by
  have he : v.filter (· < J.Y) = ∅ := filter_eq_empty_iff.mpr fun _ h =>
    (mem_Ico.mp (mem_words.mp hv h)).1.not_gt
  rw [charge,he,after_empty,Slot.all,inter_eq_left.mpr (mem_words.mp hv)]

variable {w : Finset ℕ}

theorem firstBad_iff (hj : J ∈ P.bins) (hn : 0 < n) (hu : u ∈ words A J.Y)
    (hv : v ∈ words J.Y J.R) (hw : w ∈ words J.R C) :
    P.firstBad J n (u ∪ (v ∪ w)) ↔ (P.front hj).clean n u ∧ ¬ ordinary ξ T (after n u) v := by
  have ht := adjacent_union J.order.le (P.inside _ hj).2 hv hw
  have hl : charge J n (u ∪ (v ∪ w)) = if ordinary ξ T (after n u) v then 0 else v.card := by
    rw [charge_right hu ht hn (Ico_subset_Ico le_rfl (P.inside _ hj).2),
      charge_left hv hw _ (Subset.refl _),charge_here hv]
  rw [firstBad,hl,(P.front hj).clean_iff hn hu]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun K hk => ?_,fun ho => ?_⟩
    · rw [← charge_left hu ht n ((P.front hj).sub hk)]
      exact h K (mem_filter.mp hk).1 (mem_filter.mp hk).2
    · simp [ho] at g
  rintro ⟨h,g⟩
  constructor
  · intro K hk hl
    have he : K ∈ (P.front hj).bins := mem_filter.mpr ⟨hk,hl⟩
    rw [charge_left hu ht n ((P.front hj).sub he)]
    exact h _ he
  rw [ite_eq_right g]
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun e => g (e.symm ▸ ordinary_empty ..))

theorem score_split (hj : J ∈ P.bins) (hn : 0 < n) (hu : u ∈ words A J.Y)
    (hv : v ∈ words J.Y J.R) (hw : w ∈ words J.R C)
    (hf : (P.front hj).clean n u) (hg : ¬ ordinary ξ T (after n u) v) :
    P.score n (u ∪ (v ∪ w)) = v.card + (P.back hj).score (after (after n u) v) w := by
  have ht := adjacent_union J.order.le (P.inside _ hj).2 hv hw
  conv_lhs => rw [P.bisect hj]
  rw [score_joint _ _ hn hu ht,score_joint _ _ (after_pos hn _) hv hw,
    ((P.front hj).score_info hn hu).1.mpr hf,zero_add,middle,score_single _ _ _ _ hv,
    ite_eq_right hg]

end Tiling


end

end Paper
end PierceResidues
