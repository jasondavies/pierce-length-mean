module

public import PierceObservable

/-!
# The independent digits on an arbitrary finite set and the mean count
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {s : Finset ℕ}

theorem independent_sum (f g : ℕ → ℝ) (s : Finset ℕ) :
    ∑ u ∈ s.powerset, ∏ a ∈ s, (if a ∈ u then f a else g a) =
      ∏ a ∈ s, (f a + g a) := by
  rw [prod_add]
  refine sum_congr rfl fun u hu => ?_
  have h1 : s.filter (· ∈ u) = u := by
    ext a
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun ha => mem_powerset.mp hu ha
  have h2 : s.filter (· ∉ u) = s \ u := by ext; simp
  rw [prod_ite,h1,h2]

/-- Prescribe the inclusion or exclusion of any finite set of digits. -/
theorem selection_probability (ha : 1 ≤ A) (hx : A ≤ X) (hs : s ⊆ Ico A X)
    (v : Finset ℕ) :
    prob A X (fun u => ∀ a ∈ s, a ∈ u ↔ a ∈ v) =
      ∏ a ∈ s, if a ∈ v then (1:ℝ)/(a+1) else 1-1/(a+1:ℝ) := by
  let f (a : ℕ) := if a ∈ s ∧ a ∉ v then 0 else (1:ℝ)/(a+1)
  let g (a : ℕ) := if a ∈ s ∧ a ∈ v then 0 else (1:ℝ)-1/(a+1:ℝ)
  rw [prob_indicator]
  refine Eq.trans (b := ∑ u ∈ (Ico A X).powerset,
    ∏ a ∈ Ico A X, if a ∈ u then f a else g a) ?_ ?_
  · refine sum_congr rfl fun u hu => ?_
    split
    · next h =>
      rw [← independent_mass ha hx hu,independentWord]
      refine prod_congr rfl fun a _ => ?_
      by_cases he : a ∈ s
      · simp only [h a he,f,g,he]
        split <;> simp_all only [not_true_eq_false,true_and,ite_false]
      · simp [f,g,he]
    · next h =>
      push Not at h
      obtain ⟨a,has,he⟩ := h
      symm
      refine prod_eq_zero (hs has) ?_
      by_cases hu' : a ∈ u <;> simp_all [f,g]
  rw [independent_sum]
  refine Eq.trans ?_ ((prod_ite_mem (Ico A X) s
    (fun a => if a ∈ v then (1:ℝ)/(a+1) else 1-1/(a+1:ℝ))).trans (by rw [inter_eq_right.mpr hs]))
  refine prod_congr rfl fun a _ => ?_
  by_cases h : a ∈ s <;> by_cases e : a ∈ v <;> simp [f,g,h,e]

theorem digit_probability (ha : 1 ≤ A) (hx : A ≤ X) (h : a ∈ Ico A X) :
    prob A X (fun u => a ∈ u) = (1:ℝ)/(a+1) := by
  simpa using selection_probability ha hx (singleton_subset_iff.mpr h) {a}

/-- This identifies the parameter μ of both tail estimates with the expectation. -/
theorem mean_count (ha : 1 ≤ A) (hx : A ≤ X) :
    ∑ u ∈ words A X, mass A X u * u.card = mu A X := by
  unfold mu
  refine Eq.trans ?_ (sum_congr rfl (fun _ h => digit_probability ha hx h))
  simp_rw [prob_indicator]
  rw [sum_comm (s := Ico A X)]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  congr 3
  ext a
  exact (mem_filter.trans (and_iff_right_of_imp fun h => mem_words.mp hu h)).symm

/-- The same finite-dimensional distributions for the real floor algorithm.
Cylinders use open endpoints, and their union has full measure by cylinder_union. -/
theorem real_selection (ha : 1 ≤ A) (hx : A ≤ X) (hs : s ⊆ Ico A X) (v : Finset ℕ) :
    let S := (words A X).filter (fun u : Finset ℕ => ∀ a ∈ s, a ∈ u ↔ a ∈ v)
    (A:ℝ) * MeasureTheory.volume.real (⋃ u ∈ S, realCylinder X (listed u)) =
      ∏ a ∈ s, if a ∈ v then (1:ℝ)/(a+1) else 1-1/(a+1:ℝ) := by
  intro S
  let f := fun u => realCylinder X (listed u)
  have hd : (S : Set (Finset ℕ)).PairwiseDisjoint f := by
    refine Set.pairwiseDisjoint_iff.mpr fun u _ w _ h => ?_
    obtain ⟨x,⟨y,hy⟩,z,hz⟩ := h
    exact listed_inj (hy.unique hz).1
  have hm (u : Finset ℕ) (hu : u ∈ S) : MeasurableSet (f u) ∧
      MeasureTheory.volume (f u) ≠ ⊤ := by
    obtain ⟨b,c,he,_⟩ := cylinder_interval ha hx (listed_valid hx (mem_filter.mp hu).1)
    unfold f
    rw [he,Real.volume_Ioo]
    exact ⟨measurableSet_Ioo,by finiteness⟩
  rw [MeasureTheory.measureReal_biUnion_finset hd (fun _ h => (hm _ h).1)
    (fun _ h => (hm _ h).2),mul_sum,← selection_probability ha hx hs v,prob_eq]
  exact sum_congr rfl fun _ h => real_law ha hx (mem_filter.mp h).1

end

end Paper
end PierceResidues
