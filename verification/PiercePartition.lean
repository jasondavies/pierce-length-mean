module

public import PierceCargo

/-!
# Partitioning sums of words by tests on their entering denominator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {k i l : ℕ} {q : ℕ → ℂ} {P : Gate}

def UniquePart (s : Finset ι) (G : ι → Gate) (P : Gate) (n A C : ℕ) :=
  ∀ m, 0 < m → m ∣ n → ∀ u ∈ words A C,
    (∀ i ∈ s, G i m u → P m u) ∧ (P m u → ∃! i, i ∈ s ∧ G i m u)

theorem UniquePart.sum {s : Finset ι} {G : ι → Gate} (h : UniquePart s G P n A C)
    (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N) :
    batch n B q ω A C P f = ∑ i ∈ s, batch n B q ω A C (G i) f := by
  classical
  simp only [batch_formula]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun u hu => ?_
  rw [← smul_sum,← pin_decomp f,map_sum]
  refine congrArg (_ • ·) ?_
  simp only [map_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨ht,he⟩ := h _ (residual_pos r) (residual_dvd r) _ hu
  simp only [ship_pin]
  by_cases hp : P (residual r) u
  · obtain ⟨i,⟨hi,hh⟩,hl⟩ := he hp
    rw [ite_eq_left hp,sum_eq_single_of_mem i hi,ite_eq_left hh]
    exact fun j hj hji => ite_eq_right (fun hx => hji (hl j ⟨hj,hx⟩))
  rw [ite_eq_right hp]
  exact (sum_eq_zero (fun i hi => ite_eq_right (fun hx => hp (ht i hi hx)))).symm

theorem UniquePart.bound {s : Finset ι} {G : ι → Gate} (h : UniquePart s G P n A C)
    (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N) :
    volume (batch n B q ω A C P f) ≤ ∑ i ∈ s, volume (batch n B q ω A C (G i) f) := by
  rw [h.sum]
  exact volume_sum ..

def piece (A C : ℕ) (u : Finset ℕ) := u ∩ Ico A C

theorem piece_mem (A C : ℕ) (u : Finset ℕ) : piece A C u ∈ words A C :=
  mem_words.mpr (inter_subset_right ..)

theorem piece_joint (ha : A ≤ Y) (hy : Y ≤ C) (hu : u ∈ words A C) :
    piece A Y u ∪ piece Y C u = u := by
  rw [piece,piece,← inter_union_distrib_left,Ico_union_Ico_eq_Ico ha hy,inter_eq_left.mpr (mem_words.mp hu)]

theorem piece_first (hu : u ∈ words A Y) (hv : v ∈ words Y C) : piece A Y (u ∪ v) = u := by
  have hd := adjacent_disjoint (mem_words.mpr (Subset.refl (Ico A Y))) hv
  rw [piece,union_inter_distrib_right,inter_eq_left.mpr (mem_words.mp hu),
    disjoint_iff_inter_eq_empty.mp hd.symm,union_empty]

theorem piece_last (hu : u ∈ words A Y) (hv : v ∈ words Y C) : piece Y C (u ∪ v) = v := by
  have hd := adjacent_disjoint hu (mem_words.mpr (Subset.refl (Ico Y C)))
  rw [piece,union_inter_distrib_right,inter_eq_left.mpr (mem_words.mp hv),
    disjoint_iff_inter_eq_empty.mp hd,empty_union]

theorem batch_empty_gate (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N)
    (h : ∀ m, 0 < m → m ∣ n → ∀ u ∈ words A C, ¬ P m u) :
    batch n B q ω A C P f = 0 := by
  rw [← pin_decomp f,map_sum]
  refine sum_eq_zero fun r _ => ?_
  rw [batch_formula]
  refine sum_eq_zero fun u hu => ?_
  rw [ship_pin,ite_eq_right (h _ (residual_pos r) (residual_dvd r) _ hu),smul_zero]

theorem volume_zero (n B : ℕ) : volume (0 : Bundle n B) = 0 := by simp [volume]


end

end Paper
end PierceResidues
