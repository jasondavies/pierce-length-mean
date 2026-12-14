module

public import PierceTotals

/-!
# A comparison criterion in terms of two weighted batches
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i l k : ℕ} {P S : Gate} {δ E t : ℝ}

def shade (D : ℕ) (z : ℕ → ℂ) (a : ℕ) := z (Nat.log D a)

theorem shade_le {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (D a : ℕ) : ‖shade D z a‖ ≤ 1 :=
  (hz _).le

def countsOK (A Y C k j : ℕ) :=
  (↑(k+j:ℕ):ℝ) ≤ 1.30 * width A C ∧ 0.75*width Y C ≤ (j:ℝ)

def GroupEstimate (N D n A Y C B : ℕ) (P S : Gate) (E : ℝ) :=
  ∀ (hn : 0 < n) (ω : Weight N) (z : ℕ → ℂ), (∀ i, ‖z i‖ = 1) →
    ∀ k j, countsOK A Y C k j →
    volume (batch n B (shade D z) ω Y C (atCount S j)
      (centered (batch n B (shade D z) ω A Y (atCount P k) (initialState hn B)))) ≤ E

theorem GroupEstimate.extract (h : GroupEstimate N D n A (D^i) C B P S E)
    (hd : 2 ≤ D) (hn : 0 < n) (hb : 1 ≤ B) (ha : 0 < A) (hy : A ≤ D^i) (hc : D^i ≤ C)
    (ω : Weight N) (u : Finset ℕ) (hu : u ∈ applyCounts A (D^i) C
      (acceptedSet A C n (combineTests (D^i) P S))) :
    deltaCost B n (D^i) ((applyCounts A (D^i) C
      (acceptedSet A C n (combineTests (D^i) P S))).filter (fun v => hist D v = hist D u))
      (wordCoeff ω A C) ≤ E := by
  obtain ⟨hu,hc'⟩ := mem_filter.mp hu
  obtain ⟨hu,hp⟩ := mem_filter.mp hu
  rw [length_filter hd ha P S n i hu hc']
  let x := preCount (D^i) u
  let y := postCount (D^i) u
  let G := combineTests (D^i) (atCount P x) (atCount S y)
  have hm : u ∈ acceptedSet A C n G :=
    mem_filter.mpr ⟨hu,(counts_joint ..).mpr ⟨rfl,rfl,hp⟩⟩
  have hx : countsOK A (D^i) C x y := by
    rw [countsOK,show x+y = _ from both_counts (D^i) u,show y = _ from post_interval hu (D^i)]
    exact hc'
  have hh : allPhases B D n (D^i) (acceptedSet A C n G) (wordCoeff ω A C) E := by
    intro z hz
    exact (centered_identity hn hb ha hy hc ω (shade D z) (atCount P x) (atCount S y)).le.trans
      (h hn ω z hz x y hx)
  exact hh.extract_all (filter_subset ..) (mem_image_of_mem _ hm)

theorem GroupEstimate.bound (h : GroupEstimate N D n (D^l) (D^i) (D^j) B P S E)
    (hd : Spacious D) (hn : 0 < n) (hb : 1 ≤ B) (hy : l ≤ i) (hc : i ≤ j)
    (hp : ∀ u ∈ words (D^l) (D^j), allowed (D^l) (D^i) (D^j) u → product u ≤ B)
    (ω : Weight N) (he : 0 ≤ E) :
    pairNorm ω D n (D^l) (D^i) (D^j) (applyCounts (D^l) (D^i) (D^j)
      (acceptedSet (D^l) (D^j) n (combineTests (D^i) P S))) ≤
        exp (0.00005 * width (D^l) (D^j)) * E := by
  let K := applyCounts (D^l) (D^i) (D^j) (acceptedSet (D^l) (D^j) n (combineTests (D^i) P S))
  have ha := Nat.one_le_pow l D (show 0 < D by have := hd.1; omega)
  have hu (u : Finset ℕ) (h : u ∈ K) := (mem_filter.mp h).2
  have hs : K ⊆ words (D^l) (D^j) := (filter_subset ..).trans (filter_subset ..)
  rw [pair_cost_eq ω _ _ hn ha hs (fun _ h => hp _ (hs h) (hu _ h))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hist_inventory hd (hy.trans hc) hs (fun u h => (hu u h).1)) he)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun r hr => ?_
  obtain ⟨u,hm,rfl⟩ := mem_image.mp hr
  have hd' : 0 < D := by have := hd.1; omega
  exact h.extract hd.1 hn hb ha (Nat.pow_le_pow_right hd' hy)
    (Nat.pow_le_pow_right hd' hc) ω u hm

theorem rejected_eq (P : Gate) (n A C : ℕ) :
    (∑ u ∈ words A C \ acceptedSet A C n P, mass A C u) = prob A C (fun u => ¬P n u) := by
  rw [prob_eq,acceptedSet]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp
  exact fun h => Or.inl h


end

end Paper
end PierceResidues
