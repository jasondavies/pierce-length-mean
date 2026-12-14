module

public import PierceComplex
public import PierceCounts

/-!
# Reduction to bounds for the two local residue laws

All pairs use the same count tests. The first test counts the complete
word, the second counts just the part starting at the junction.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N n D A Y C : ℕ} {L δ E η : ℝ} {K : Finset (Finset ℕ)}

def allowed (A Y C : ℕ) (u : Finset ℕ) : Prop :=
  (u.card:ℝ) ≤ 1.30 * width A C ∧
  0.75 * width Y C ≤ ((u ∩ Ico Y C).card : ℝ)

open scoped Classical

def applyCounts (A Y C : ℕ) (K : Finset (Finset ℕ)) :=
  K.filter (allowed A Y C)

theorem loss_counts (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) :
    prob A C (fun u => ¬allowed A Y C u) ≤ 3 * exp (-0.033*width Y C) := by
  have x := prob_union A C (fun u => 1.30*width A C < (u.card:ℝ))
    (fun u => ((u ∩ Ico Y C).card : ℝ) < 0.75 * width Y C)
  refine (prob_mono (fun u _ => ?_)).trans (x.trans ?_)
  · simp only [allowed, not_and_or, not_le, imp_self]
  · rw [prob_right ha hy hc (fun u => (u.card:ℝ) < 0.75 * width Y C)]
    have hw := width_nonneg (ha.trans hy) hc
    have h : width Y C ≤ width A C := sub_le_sub_left (Real.log_le_log
      (by positivity) (by exact_mod_cast hy)) _
    have e := upper_loss ha (hy.trans hc) le_rfl
    have f := lower_loss (ha.trans hy) hc le_rfl hw
    have a : exp (-0.038 * width A C) ≤ exp (-0.033 * width Y C) :=
      exp_le_exp.mpr (by linarith)
    have b : exp (0.25 - 0.034*width Y C) ≤ 2 * exp (-0.033*width Y C) := by
      rw [sub_eq_add_neg, exp_add]
      refine mul_le_mul ?_ (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by norm_num)
      exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    linarith

theorem filtered_loss (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C)
    (h : ∑ u ∈ words A C \ K, mass A C u ≤ δ) :
    ∑ u ∈ words A C \ applyCounts A Y C K, mass A C u ≤ δ + 3 * exp (-0.033*width Y C) := by
  have aux (s : Finset (Finset ℕ)) :
      ∑ u ∈ words A C \ s, mass A C u = prob A C (fun u => u ∉ s) := by
    rw [prob_eq, sdiff_eq_filter]
  rw [aux] at h ⊢
  refine le_trans (prob_mono ?_) ((prob_union A C (fun u => u ∉ K)
    (fun u => ¬allowed A Y C u)).trans (add_le_add h (loss_counts ha hy hc)))
  intro u _
  simp only [applyCounts, mem_filter, not_and_or, imp_self]

theorem sampling_sizes {P : ℕ} (hn : 0 < n) (hc : 0 < C) (hp : 0 < P)
    (hl : 0 ≤ L) (hen : 0.90 * L ≤ log n) (hec : log C ≤ 0.001*L)
    (hep : log P ≤ 0.44*L) :
    (C:ℝ) * P / n ≤ exp (-0.45*L) ∧
      Real.sqrt ((C:ℝ)/n) * P ≤ exp (-0.005*L) := by
  constructor
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity)]
    linarith

theorem retained_sizes (hn : 0 < n) (ha : 1 ≤ A) (hc : A ≤ C)
    (hl : 0 ≤ L) (hen : 0.90 * L ≤ log n) (hec : log C ≤ 0.001*L)
    (hep : 1.30*width A C * log C ≤ 0.44*L)
    {u : Finset ℕ} (hu : u ∈ words A C) (h : (u.card:ℝ) ≤ 1.30 * width A C) :
    (C:ℝ) * product u / n ≤ exp (-0.45*L) ∧
      Real.sqrt ((C:ℝ)/n) * product u ≤ exp (-0.005*L) :=
  sampling_sizes hn (ha.trans hc) (product_pos (words_sub ha hu)) hl hen hec
    ((log_product_upper ha hu).trans ((mul_le_mul_of_nonneg_right h
      (log_natCast_nonneg C)).trans hep))

/-- Only an unweighted loss and the sum of Gram norms remain for a pair. -/
def residuePair (N D n A Y C : ℕ) (δ E : ℝ) : Prop :=
  ∃ K ⊆ words A C, (∑ u ∈ words A C \ K, mass A C u) ≤ δ ∧
    ∀ ω : Weight N, pairNorm ω D n A Y C (applyCounts A Y C K) ≤ E

theorem residuePair.bound (r : residuePair N D n A Y C δ E)
    (hn : 0 < n) (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) (hl : 0 ≤ L)
    (hen : 0.90 * L ≤ log n) (hec : log C ≤ 0.001*L)
    (hep : 1.30 * width A C * log C ≤ 0.44*L) :
    pairBound N D n A Y C
      (E + 2*exp (-0.005*L) + 2*(δ + 3*exp (-0.033 * width Y C) + exp (-0.45*L))) := by
  obtain ⟨s,h,loss,b⟩ := r
  have p (u) (hu : u ∈ applyCounts A Y C s) := retained_sizes hn ha (hy.trans hc) hl hen hec hep
    (h (mem_filter.mp hu).1) (mem_filter.mp hu).2.1
  have pr : Retain A C n (applyCounts A Y C s) (δ + 3*exp (-0.033 * width Y C)) (exp (-0.45*L)) :=
    ⟨(filter_subset _ _).trans h, filtered_loss ha hy hc loss, fun u hu => (p u hu).1⟩
  exact pr.pair hn ha hy hc (exp_pos _).le (residue_transfer hn ha (hy.trans hc)
    pr.sub (exp_pos _).le (fun u hu => (p u hu).2) b)


theorem last_interval (N D : ℕ) (hn : 0 < n) (ha : 1 ≤ A) (hc : A ≤ C)
    (hl : 0 ≤ L) (hen : 0.90 * L ≤ log n) (hec : log C ≤ 0.001*L)
    (hep : 1.30 * width A C * log C ≤ 0.44*L) :
    lastBound N D n A C (2*(exp (-0.038 * width A C) + exp (-0.45*L))) := by
  let K := (words A C).filter (fun u => (u.card:ℝ) ≤ 1.30 * width A C)
  have e : words A C \ K = (words A C).filter (fun u => 1.30*width A C < (u.card:ℝ)) := by
    ext u
    rw [sdiff_eq_filter]
    simp only [K, mem_filter, not_and_or, not_le]
    tauto
  have r : Retain A C n K (exp (-0.038 * width A C)) (exp (-0.45*L)) := by
    refine ⟨filter_subset _ _, ?_, fun u hu => ?_⟩
    · rw [e, ← prob_eq]
      exact upper_loss ha hc le_rfl
    · exact (retained_sizes hn ha hc hl hen hec hep (mem_filter.mp hu).1 (mem_filter.mp hu).2).1
  exact r.last hn ha hc (exp_pos _).le N D

theorem pairBound.mono (h : pairBound N D n A Y C E) (le : E ≤ η) :
    pairBound N D n A Y C η :=
  fun ω f B hb hf => (h ω f B hb hf).trans (mul_le_mul_of_nonneg_left le hb)

theorem lastBound.mono (h : lastBound N D n A C E) (le : E ≤ η) :
    lastBound N D n A C η :=
  fun ω f B hb hf => (h ω f B hb hf).trans (mul_le_mul_of_nonneg_left le hb)

end

end Paper
end PierceResidues
