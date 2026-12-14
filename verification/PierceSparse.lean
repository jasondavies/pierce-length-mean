module

public import PiercePaint

/-!
# Splitting selected words at their last occupied bin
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

variable (W : Window ξ T)

def sparse (R : ℕ) (u : Finset ℕ) :=
  (∀ a ∈ u, a ∈ W.useAt R) ∧ (∀ a ∈ u, ∀ b ∈ u, b < a → b < W.start a)

def listAt (R j : ℕ) := (words W.A R).filter fun u => u.card = j ∧ W.sparse R u

def chosen (R j : ℕ) : Gate := fun m u => (u.card = j ∧ W.sparse R u) ∧ caps ξ T m u

def tint (q : ℕ → ℂ) := ∀ a ∈ W.useAt W.C, q a = W.z (W.start a)

theorem use_sub (ha : a ∈ W.useAt R) : W.A ≤ W.start a ∧ W.start a ≤ a := by
  refine ⟨?_,W.start_le a⟩
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  rw [W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1]
  exact (W.inside J (mem_filter.mp hj).1).1

theorem use_mono (h : R ≤ Y) (hy : Y ≤ W.C) : W.useAt R ⊆ W.useAt Y := by
  intro a ha
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hj,hr,_⟩ := mem_filter.mp hj
  exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,hr.trans h,hy⟩,ha⟩

theorem use_before (ha : a ∈ W.useAt R) (hd : d ∈ W.useAt R) (h : d < W.start a) :
    d ∈ W.useAt (W.start a) := by
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨K,hk,hd⟩ := mem_biUnion.mp hd
  have hj' := (mem_filter.mp hj).1
  have hk' := (mem_filter.mp hk).1
  rw [W.start_eq hj' (mem_filter.mp ha).1] at h ⊢
  refine mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hk',?_,W.below hj⟩,hd⟩
  have he := (mem_Ico.mp (mem_filter.mp hd).1).1
  by_contra hn
  have hi : J.Y ∈ K.all := mem_Ico.mpr ⟨he.trans h.le,not_le.mp hn⟩
  have hh := W.unique hj' (mem_Ico.mpr ⟨le_rfl,J.order⟩) hk' hi
  exact (he.trans_lt h).ne (congrArg Slot.Y hh.symm)

theorem sparse_words (h : W.sparse R u) : u ∈ words W.A R := by
  refine mem_words.mpr fun a ha => ?_
  have h1 := h.1 _ ha
  exact mem_Ico.mpr ⟨(W.use_sub h1).1.trans (W.start_le _),(W.mem_use h1).2.1⟩

theorem list_iff : u ∈ W.listAt R j ↔ u.card = j ∧ W.sparse R u :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨W.sparse_words h.2,h⟩⟩

theorem list_zero (R : ℕ) : W.listAt R 0 = {∅} := by
  ext u
  rw [list_iff,card_eq_zero,mem_singleton]
  exact ⟨And.left,by rintro rfl; simp [sparse]⟩

theorem list_cons (ha : a ∈ W.useAt R) (hu : u ∈ W.listAt (W.start a) j) :
    u ∪ {a} ∈ W.listAt R (j+1) := by
  obtain ⟨hj,h⟩ := W.list_iff.mp hu
  have lt (b : ℕ) (hb : b ∈ u) := (W.mem_use (h.1 _ hb)).2.1
  have h0 := W.mem_use ha
  have hu' := W.start_le a
  rw [list_iff,union_singleton,card_insert_of_notMem (fun hh => (lt _ hh).not_ge hu'),hj]
  refine ⟨rfl,?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ha
    · exact W.use_mono (hu'.trans h0.2.1.le) h0.2.2.1 (h.1 _ hb)
  intro b hb d hd hdb
  rcases mem_insert.mp hd with rfl|hd'
  · rcases mem_insert.mp hb with h'|hb
    · exact False.elim (hdb.ne h'.symm)
    · exact False.elim (hdb.not_ge ((lt _ hb).le.trans hu'))
  rcases mem_insert.mp hb with rfl|hb
  · exact lt _ hd'
  exact h.2 _ hb _ hd' hdb

theorem list_last (hu : u ∈ W.listAt R (j+1)) :
    ∃ a ∈ W.useAt R, ∃ v ∈ W.listAt (W.start a) j, v ∪ {a} = u := by
  obtain ⟨hj,h⟩ := W.list_iff.mp hu
  have hn : u.Nonempty := card_pos.mp (by omega)
  let a := u.max' hn
  have ha : a ∈ u := max'_mem _ _
  have ht : ∀ d ∈ u.erase a, d < W.start a := fun d hd =>
    h.2 _ ha _ (mem_erase.mp hd).2 (lt_of_le_of_ne (le_max' u d (mem_erase.mp hd).2)
      (mem_erase.mp hd).1)
  refine ⟨a,h.1 _ ha,u.erase a,?_,by rw [union_singleton,insert_erase ha]⟩
  rw [list_iff,card_erase_of_mem ha,hj,Nat.add_sub_cancel]
  exact ⟨rfl,fun _ hd => W.use_before (h.1 _ ha) (h.1 _ (mem_erase.mp hd).2) (ht _ hd),
    fun _ hb _ hd => h.2 _ (mem_erase.mp hb).2 _ (mem_erase.mp hd).2⟩

end Window


end

end Paper
end PierceResidues
