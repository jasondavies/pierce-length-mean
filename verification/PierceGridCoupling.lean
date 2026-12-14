module

public import PierceMatch

/-!
# A joint law of a rational starting point and an independent word
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {s : Finset ℕ} {E : ℝ} {H : ℕ → Finset ℕ → ℝ} {m Z i : ℕ}

def GridCoupling (N X : ℕ) (s : Finset ℕ) (H : ℕ → Finset ℕ → ℝ) :=
  Grid N s ∧ Coupling s (words 1 X) (fun _ => 1/(s.card:ℝ)) (mass 1 X) H

def mismatch (N D X : ℕ) (m : ℕ) (u : Finset ℕ) :=
  record N D (digits N X m) ≠ record N D u

theorem match_grid (hs : Grid N s) (hN : 1 ≤ N) (hX : 1 ≤ X)
    (he : distanceLE (gridLaw N D X s) (modelLaw N D X) E) :
    ∃ H, GridCoupling N X s H ∧ eventMass s (words 1 X) H (mismatch N D X) ≤ E := by
  have hp := hs.pos hN
  have hl : Distribution s (fun _ => 1/(s.card:ℝ)) := by
    refine ⟨fun _ _ => by positivity,?_⟩
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hp.ne']
  have hr : Distribution (words 1 X) (mass 1 X) := ⟨fun _ h => mass_pos le_rfl hX h,mass_sum le_rfl hX⟩
  have he' : gridLaw N D X s = fun f =>
      ∑ m ∈ s, 1/(s.card:ℝ) * f (record N D (digits N X m)) := by
    funext f
    rw [gridLaw,avg,← mul_sum,one_div,div_eq_inv_mul]
  rw [he'] at he
  obtain ⟨K,hK,h⟩ := hl.strict_couple hr (fun m => record N D (digits N X m)) (record N D) he
  exact ⟨K,⟨hs,hK⟩,h⟩

def tally (Z : ℕ) (u : Finset ℕ) := (u.filter (· < Z)).card

theorem tally_grid (hm : m ≤ N) (hz : 1 ≤ Z) (hx : Z ≤ X) :
    tally Z (digits N X m) = (digits N Z m).card := by
  rw [tally,digits_append N m hx,(split_filters (mem_words.mpr (digits_subset hz hm))
    (open_cut_mem hx (cut_grid hz hm).2.2.1)).1]

def beforeCells (D i : ℕ) (u : Finset ℕ) := (u.filter (fun a => Nat.log D a < i)).card

theorem before_sum (D i : ℕ) (u : Finset ℕ) :
    beforeCells D i u = ∑ h ∈ range i, hist D u h := by
  rw [beforeCells,card_eq_sum_card_fiberwise (f := Nat.log D) (t := range i)
    (fun _ h => mem_range.mpr (mem_filter.mp h).2)]
  refine sum_congr rfl fun h hh => ?_
  unfold hist
  congr 1
  ext a
  simp only [mem_filter]
  have := mem_range.mp hh
  grind

theorem tally_bounds (D Z : ℕ) (u : Finset ℕ) :
    let i := Nat.log D Z
    beforeCells D i u ≤ tally Z u ∧ tally Z u ≤ beforeCells D i u + hist D u i := by
  intro i
  constructor
  · refine card_le_card fun a ha => ?_
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun e => h.not_ge (Nat.log_mono_right e)⟩
  · rw [beforeCells,hist,← card_union_of_disjoint (disjoint_filter.mpr (by
      intro a _ h e
      exact h.ne e))]
    refine card_le_card fun a ha => ?_
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    rcases (Nat.log_mono_right (b := D) h.le).eq_or_lt with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)

theorem same_histogram (he : hist D u = hist D v) (Z : ℕ) :
    |(tally Z u:ℝ) - tally Z v| ≤ hist D v (Nat.log D Z) := by
  have h1 := tally_bounds D Z u
  have h2 := tally_bounds D Z v
  simp only [before_sum,he] at h1 h2
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega


end

end Paper
end PierceResidues
