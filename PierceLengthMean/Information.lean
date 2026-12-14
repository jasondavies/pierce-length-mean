module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite information bounds for total variation

The finite probability lemma used in `research/october/digit-law-transition.tex`.
This module does not formalize the Pierce pattern intervals or the Gaussian limit.
-/

@[expose] public section

namespace PierceLengthMean.Information

variable {α : Type*}

/-- The sum of positive deficits; equal to total variation for laws of equal mass. -/
noncomputable def deficit (s : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ i ∈ s, max (q i - p i) 0

theorem deficit_eq_half_abs (s : Finset α) (p q : α → ℝ)
    (hmass : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    deficit s p q = (∑ i ∈ s, |p i - q i|) / 2 := by
  have hpoint : ∀ i, |p i - q i| = 2 * max (q i - p i) 0 - (q i - p i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hmass]
  simp [deficit]

/-- Atoms of mass at least `τ` number at most `1/τ`. Their total deficit is
at most `δ/τ` if each individual deficit is at most `δ`. -/
theorem deficit_upper (s : Finset α) (p q : α → ℝ) (δ τ : ℝ)
    (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hmass : ∑ i ∈ s, q i = 1) (herr : ∀ i ∈ s, q i - p i ≤ δ) :
    deficit s p q ≤ (∑ i ∈ s.filter (fun i => q i < τ), q i) + δ / τ := by
  classical
  let G := s.filter (fun i => τ ≤ q i)
  let H := s.filter (fun i => ¬ τ ≤ q i)
  have hsplit : deficit s p q =
      (∑ i ∈ G, max (q i - p i) 0) + ∑ i ∈ H, max (q i - p i) 0 := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun i => τ ≤ q i) _).symm
  have hgood : (∑ i ∈ G, max (q i - p i) 0) ≤ (G.card : ℝ) * δ := by
    calc (∑ i ∈ G, max (q i - p i) 0) ≤ ∑ _i ∈ G, δ := by
          apply Finset.sum_le_sum
          intro i hi
          exact max_le (herr i (Finset.mem_filter.mp hi).1) hδ
      _ = (G.card : ℝ) * δ := by simp
  have hbad : (∑ i ∈ H, max (q i - p i) 0) ≤ ∑ i ∈ H, q i := by
    apply Finset.sum_le_sum
    intro i hi
    have his := (Finset.mem_filter.mp hi).1
    exact max_le (by linarith [hp i his]) (hq i his)
  have hcard : (G.card : ℝ) * τ ≤ 1 := by
    calc (G.card : ℝ) * τ = ∑ _i ∈ G, τ := by simp
      _ ≤ ∑ i ∈ G, q i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ s, q i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i hi _ => hq i hi)
      _ = 1 := hmass
  have herror : (G.card : ℝ) * δ ≤ δ / τ := by
    rw [le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_right hcard hδ]
  have heq : H = s.filter (fun i => q i < τ) := by simp [H]
  rw [hsplit, heq]
  rw [heq] at hbad
  linarith

/-- A law supported on at most `A` atoms misses all but mass `A*τ` of the
reference law's atoms of mass less than `τ`. -/
theorem deficit_lower (s : Finset α) (p q : α → ℝ) (A τ : ℝ)
    (hτ : 0 ≤ τ) (hA : ((s.filter (fun i => p i ≠ 0)).card : ℝ) ≤ A) :
    (∑ i ∈ s.filter (fun i => q i < τ), q i) - A * τ ≤ deficit s p q := by
  classical
  have hpoint : ∀ i ∈ s,
      (if q i < τ then q i else 0) ≤ max (q i - p i) 0 +
        (if p i ≠ 0 then τ else 0) := by
    intro i _
    by_cases hpi : p i = 0
    · simp only [hpi, ne_eq, not_true_eq_false, ite_false, sub_zero, add_zero]
      split_ifs <;> simp only [le_max_left, le_max_right]
    · simp only [hpi, ne_eq, not_false_eq_true, ite_true]
      split_ifs with hqi
      · linarith [le_max_right (q i - p i) 0]
      · linarith [le_max_right (q i - p i) 0]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have := mul_le_mul_of_nonneg_right hA hτ
  unfold deficit
  linarith

end PierceLengthMean.Information
