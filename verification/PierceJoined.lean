module

public import PierceSeed

/-!
# Joining two adjacent systems of bins
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

namespace Window

variable (U W : Window ξ T) (h : U.C = W.A)

include h in
theorem across {J K : Slot ξ T} (hj : J ∈ U.bins) (hk : K ∈ W.bins) :
    Disjoint J.all K.all := by
  have h1 := (U.inside _ hj).2
  have h2 := (W.inside _ hk).1
  refine disjoint_left.mpr fun a ha hb => ?_
  have h3 := (mem_Ico.mp ha).2
  have h4 := (mem_Ico.mp hb).1
  omega

def joined (h : U.C = W.A) : Window ξ T where
  A := U.A
  C := W.C
  pos := U.pos
  order := U.order.trans (h.le.trans W.order)
  top := W.top
  bins := U.bins ∪ W.bins
  inside J hj := by
    rcases mem_union.mp hj with hl|hr
    · obtain ⟨ha,hc⟩ := U.inside J hl
      exact ⟨ha,hc.trans (h.le.trans W.order)⟩
    · obtain ⟨ha,hc⟩ := W.inside J hr
      exact ⟨U.order.trans (h.le.trans ha),hc⟩
  sep := by
    intro J hj K hk hn
    rcases mem_union.mp hj with h1|h1 <;> rcases mem_union.mp hk with h2|h2
    · exact U.sep h1 h2 hn
    · exact U.across W h h1 h2
    · exact (U.across W h h2 h1).symm
    · exact W.sep h1 h2 hn
  z := fun _ => 1
  size := fun _ => norm_one.le

theorem joined_tint : (U.joined W h).tint (fun _ => 1) := fun _ _ => rfl

theorem joined_left (ha : a ∈ U.useAt U.C) (hr : W.A ≤ R) (hc : R ≤ W.C) :
    a ∈ (U.joined W h).useAt R ∧ (U.joined W h).start a = U.start a := by
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hj,hy,_⟩ := mem_filter.mp hj
  have hl : J ∈ (U.joined W h).bins := mem_union_left _ hj
  refine ⟨mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hl,hy.trans (h.le.trans hr),hc⟩,ha⟩,?_⟩
  rw [start_eq _ hl (mem_filter.mp ha).1, U.start_eq hj (mem_filter.mp ha).1]

theorem joined_right (ha : a ∈ W.useAt R) :
    a ∈ (U.joined W h).useAt R ∧ (U.joined W h).start a = W.start a := by
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  have hl : J ∈ (U.joined W h).bins := mem_union_right _ hj
  refine ⟨mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hl,hy⟩,ha⟩,?_⟩
  rw [start_eq _ hl (mem_filter.mp ha).1,W.start_eq hj (mem_filter.mp ha).1]

theorem joined_sparse (hu : U.sparse U.C u) (hv : W.sparse R v)
    (hr : W.A ≤ R) (hc : R ≤ W.C) : (U.joined W h).sparse R (u ∪ v) := by
  have hlt (a : ℕ) (ha : a ∈ u) : a < W.A := (U.mem_use (hu.1 a ha)).2.1.trans_eq h
  have hle (a : ℕ) (ha : a ∈ v) : W.A ≤ W.start a := (W.use_sub (hv.1 a ha)).1
  constructor
  · intro a ha
    rcases mem_union.mp ha with h'|h'
    · exact (U.joined_left W h (hu.1 a h') hr hc).1
    · exact (U.joined_right W h (hv.1 a h')).1
  intro a ha b hb hba
  rcases mem_union.mp ha with ha'|ha'
  · rw [(U.joined_left W h (hu.1 a ha') hr hc).2]
    refine hu.2 _ ha' _ ?_ hba
    exact (mem_union.mp hb).resolve_right fun h' =>
      (hba.trans (hlt a ha')).not_ge ((hle b h').trans (W.start_le _))
  · rw [(U.joined_right W h (hv.1 a ha')).2]
    rcases mem_union.mp hb with hb'|hb'
    · exact (hlt _ hb').trans_le (hle _ ha')
    · exact hv.2 _ ha' _ hb' hba

end Window


end

end Paper
end PierceResidues
