module

public import PierceTileCells

/-!
# The denominator and occupancy tests for a run without exceptions
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {q : ℕ → ℂ} {J : Slot ξ T}

def simpleWord (ξ T : ℝ) (u : Finset ℕ) := u.card ≤ 1 ∧ ∀ a ∈ u, regular ξ T a
def ordinary (ξ T : ℝ) : Gate := fun m u => simpleWord ξ T u ∧ caps ξ T m u

namespace Tiling

variable (P : Tiling D ξ T A C)

def good (u : Finset ℕ) := ∀ J ∈ P.bins, simpleWord ξ T (u ∩ J.all)
def clean : Gate := fun m u => P.good u ∧ caps ξ T m u

theorem good_regular (hu : u ∈ words A C) (h : P.good u) (a : ℕ) (ha : a ∈ u) :
    regular ξ T a := by
  obtain ⟨J,hj,h'⟩ := P.cover a (mem_words.mp hu ha)
  exact (h J hj).2 a (mem_inter.mpr ⟨ha,h'⟩)

theorem in_use (hq : ∀ a, ‖q a‖ ≤ 1) (hj : J ∈ P.bins) (ha : a ∈ J.all) (he : regular ξ T a) :
    a ∈ (P.window q hq).useAt C :=
  mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,(P.inside _ hj).2,le_rfl⟩,mem_filter.mpr ⟨ha,he⟩⟩

theorem good_sparse (hq : ∀ a, ‖q a‖ ≤ 1) (hu : u ∈ words A C) :
    P.good u ↔ (P.window q hq).sparse C u := by
  let W := P.window q hq
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨J,hj,h'⟩ := P.cover a (mem_words.mp hu ha)
      exact P.in_use hq hj h' (P.good_regular hu h _ ha)
    · intro a ha b hb hl
      obtain ⟨J,hj,h'⟩ := P.cover a (mem_words.mp hu ha)
      rw [W.start_eq hj h']
      by_contra hz
      have h1 : b ∈ J.all := mem_Ico.mpr ⟨not_lt.mp hz,hl.trans (mem_Ico.mp h').2⟩
      exact hl.ne (card_le_one.mp (h _ hj).1 b (mem_inter.mpr ⟨hb,h1⟩) a (mem_inter.mpr ⟨ha,h'⟩))
  intro h J hj
  have ht (a : ℕ) (ha : a ∈ u ∩ J.all) (b : ℕ) (hb : b ∈ u ∩ J.all) : ¬b < a := by
    intro hl
    have h1 := h.2 _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1 hl
    rw [W.start_eq hj (mem_inter.mp ha).2] at h1
    exact h1.not_ge (mem_Ico.mp (mem_inter.mp hb).2).1
  exact ⟨card_le_one.mpr fun a ha b hb => (not_lt.mp (ht a ha b hb)).antisymm
    (not_lt.mp (ht b hb a ha)),fun a ha => (W.mem_use (h.1 a (mem_inter.mp ha).1)).2.2.2.1⟩

theorem clean_choice (hq : ∀ a, ‖q a‖ ≤ 1) (m j : ℕ) (hu : u ∈ words A C) :
    atCount P.clean j m u ↔ (P.window q hq).chosen C j m u := by
  rw [atCount,clean,P.good_sparse hq hu,Window.chosen,and_assoc]

theorem clean_batch (hq : ∀ a, ‖q a‖ ≤ 1) (ω : Weight N) (j : ℕ) (f : Bundle n B) :
    batch n B q ω A C (atCount P.clean j) f =
      batch n B q ω A C ((P.window q hq).chosen C j) f :=
  batch_congr _ _ _ fun m _ _ _ hu => P.clean_choice hq m j hu

theorem clean_general {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N) (ω : Weight N)
    {f : Bundle n B} (hs : 3/4 ≤ σ) (hm : σ ≤ 1) (h : ∀ r, speed σ (f r))
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*C^j ≤ B) (hj : (j:ℝ) ≤ T^20) :
    volume (batch n B (shade D z) ω A C (atCount P.clean j) f) ≤
      growth T (100*ξ) * volume f * σ^j := by
  rw [P.clean_batch (shade_le hz D)]
  exact (P.window _ (shade_le hz D)).general_batch ω s hn hd hs hm h hb hf ht hj (P.tint hz)

end Tiling


end

end Paper
end PierceResidues
