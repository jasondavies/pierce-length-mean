module

public import PierceFinishPair

/-!
# Small bins aligned with the histogram cells
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

/-- The same bins are used for every choice of cell phases. -/
structure Tiling (D : ℕ) (ξ T : ℝ) (A C : ℕ) where
  pos : 0 < A
  order : A ≤ C
  top : log C ≤ T
  bins : Finset (Slot ξ T)
  inside : ∀ J ∈ bins, A ≤ J.Y ∧ J.R ≤ C
  sep : (bins : Set (Slot ξ T)).PairwiseDisjoint (fun J => J.all)
  cover : ∀ a ∈ Ico A C, ∃ J ∈ bins, a ∈ J.all
  cell : ∀ J ∈ bins, ∀ a ∈ J.all, Nat.log D a = Nat.log D J.Y
  narrow : ∀ J ∈ bins, binMass J.Y J.R ≤ 8 * growth T (-gamma ξ)

namespace Tiling

variable (P : Tiling D ξ T A C) {J K : Slot ξ T}

def window (q : ℕ → ℂ) (h : ∀ a, ‖q a‖ ≤ 1) : Window ξ T :=
  ⟨A,C,P.pos,P.order,P.top,P.bins,P.inside,P.sep,q,h⟩

theorem tint {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    (P.window (shade D z) (shade_le hz D)).tint (shade D z) := by
  intro a ha
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  have he := (mem_filter.mp hj).1
  have hf := (mem_filter.mp ha).1
  rw [Window.start_eq _ he hf]
  exact congrArg z (P.cell J he a hf)

def empty (D : ℕ) (ξ : ℝ) (ha : 0 < A) (ht : log A ≤ T) : Tiling D ξ T A A :=
  ⟨ha,le_rfl,ht,∅,by simp,by simp,by simp,by simp,by simp⟩

def singleton (D : ℕ) (J : Slot ξ T)
    (hc : ∀ a ∈ J.all, Nat.log D a = Nat.log D J.Y)
    (hn : binMass J.Y J.R ≤ 8 * growth T (-gamma ξ)) : Tiling D ξ T J.Y J.R :=
  ⟨J.pos,J.order.le,J.stop,{J},by simp,by simp,
    fun _ ha => ⟨J,mem_singleton_self _,ha⟩,by simpa,by simpa⟩

theorem sub (hj : J ∈ P.bins) : J.all ⊆ Ico A C :=
  Ico_subset_Ico (P.inside _ hj).1 (P.inside _ hj).2

theorem away (P : Tiling D ξ T A Y) (Q : Tiling D ξ T Y C)
    (hj : J ∈ P.bins) (hk : K ∈ Q.bins) : Disjoint J.all K.all :=
  adjacent_disjoint (mem_words.mpr (P.sub hj)) (mem_words.mpr (Q.sub hk))

theorem apart (P : Tiling D ξ T A Y) (Q : Tiling D ξ T Y C) : Disjoint P.bins Q.bins := by
  refine disjoint_left.mpr fun J h k => ?_
  have hi : J.Y ∈ J.all := mem_Ico.mpr ⟨le_rfl,J.order⟩
  exact disjoint_left.mp (P.away Q h k) hi hi

def glue (P : Tiling D ξ T A Y) (Q : Tiling D ξ T Y C) : Tiling D ξ T A C where
  pos := P.pos
  order := P.order.trans Q.order
  top := Q.top
  bins := P.bins ∪ Q.bins
  inside J hj := by
    rcases mem_union.mp hj with h|h
    · exact ⟨(P.inside _ h).1,(P.inside _ h).2.trans Q.order⟩
    · exact ⟨P.order.trans (Q.inside _ h).1,(Q.inside _ h).2⟩
  sep := by
    intro J hj K hk hn
    rcases mem_union.mp hj with h1|h1 <;> rcases mem_union.mp hk with h2|h2
    · exact P.sep h1 h2 hn
    · exact P.away Q h1 h2
    · exact (P.away Q h2 h1).symm
    · exact Q.sep h1 h2 hn
  cover a ha := by
    rw [← Ico_union_Ico_eq_Ico P.order Q.order] at ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨J,hj,ha⟩ := P.cover _ h
      exact ⟨J,mem_union_left _ hj,ha⟩
    · obtain ⟨J,hj,ha⟩ := Q.cover _ h
      exact ⟨J,mem_union_right _ hj,ha⟩
  cell J hj := (mem_union.mp hj).elim (P.cell J) (Q.cell J)
  narrow J hj := (mem_union.mp hj).elim (P.narrow J) (Q.narrow J)

theorem sum_bins {V : Type*} [AddCommMonoid V] (f : ℕ → V) :
    ∑ J ∈ P.bins, ∑ a ∈ J.all, f a = ∑ a ∈ Ico A C, f a := by
  rw [← sum_biUnion P.sep]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  rw [mem_biUnion]
  exact ⟨fun ⟨_,hj,ha⟩ => P.sub hj ha,P.cover a⟩

end Tiling


end

end Paper
end PierceResidues
