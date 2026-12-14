module

public import PierceFixed

/-!
# Real losses from the count restrictions

Uniform Chernoff estimates with explicit numerical margins. These apply
to any whole interval or either of the two parts of a comparison.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {A Y C : ℕ} {w z b : ℝ} {u : Finset ℕ}

theorem log_three_quarters :
    -0.288 ≤ log 0.75 ∧ log 0.75 ≤ -0.28 := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num), exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  · rw [log_le_iff_le_exp (by norm_num), exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]

theorem log_thirteen_tenths : 0.26 ≤ log 1.30 := by
  rw [le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

def prob (A C : ℕ) (p : Finset ℕ → Prop) : ℝ := by
  classical
  exact ∑ u ∈ words A C with p u, mass A C u

theorem prob_eq (A C : ℕ) (p : Finset ℕ → Prop) [DecidablePred p] :
    prob A C p = ∑ u ∈ words A C with p u, mass A C u := by
  unfold prob
  congr

theorem prob_indicator (A C : ℕ) (p : Finset ℕ → Prop) [DecidablePred p] :
    prob A C p = ∑ u ∈ words A C, if p u then mass A C u else 0 := by
  rw [prob_eq, sum_filter]

theorem prob_mono {p q : Finset ℕ → Prop} (h : ∀ u ∈ words A C, p u → q u) :
    prob A C p ≤ prob A C q := by
  classical
  rw [prob_eq, prob_eq]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mass_nonneg _ _ _)
  intro u hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨a, h u a b⟩

theorem prob_union (A C : ℕ) (p q : Finset ℕ → Prop) :
    prob A C (fun u => p u ∨ q u) ≤ prob A C p + prob A C q := by
  classical
  rw [prob_indicator, prob_indicator, prob_indicator, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have := mass_nonneg A C u
  split_ifs <;> grind

theorem prob_left (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) (p : Finset ℕ → Prop) :
    prob A C (fun w => p (w ∩ Ico A Y)) = prob A Y p := by
  classical
  rw [prob_indicator, split_sum hy hc, prob_indicator]
  refine sum_congr rfl fun s hs => ?_
  have aux (t : Finset ℕ) (ht : t ∈ words Y C) : (s ∪ t) ∩ Ico A Y = s := by
    have hd := adjacent_disjoint (mem_words.mpr (Subset.refl (Ico A Y))) ht
    rw [union_inter_distrib_right, inter_eq_left.mpr (mem_words.mp hs),
      disjoint_iff_inter_eq_empty.mp hd.symm, union_empty]
  by_cases h : p s
  · rw [ite_eq_left h, ← mul_one (mass A Y s), ← mass_sum (ha.trans hy) hc, mul_sum]
    exact sum_congr rfl fun t ht => by rw [aux t ht, ite_eq_left h, mass_mul ha hy hs ht]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun t ht => by rw [aux t ht, ite_eq_right h]

theorem prob_right (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) (p : Finset ℕ → Prop) :
    prob A C (fun w => p (w ∩ Ico Y C)) = prob Y C p := by
  classical
  rw [prob_indicator, split_sum hy hc, sum_comm, prob_indicator]
  refine sum_congr rfl fun t ht => ?_
  have aux (s : Finset ℕ) (hs : s ∈ words A Y) : (s ∪ t) ∩ Ico Y C = t := by
    have hd := adjacent_disjoint hs (mem_words.mpr (Subset.refl (Ico Y C)))
    rw [union_inter_distrib_right, inter_eq_left.mpr (mem_words.mp ht),
      disjoint_iff_inter_eq_empty.mp hd, empty_union]
  by_cases h : p t
  · rw [ite_eq_left h, ← one_mul (mass Y C t), ← mass_sum ha hy, sum_mul]
    exact sum_congr rfl fun s hs => by rw [aux s hs, ite_eq_left h, mass_mul ha hy hs ht]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun s hs => by rw [aux s hs, ite_eq_right h]


theorem count_threshold (ha : 1 ≤ A) (hc : A ≤ C) (hz : 0 < z)
    (p : Finset ℕ → Prop) (h : ∀ u, p u → b ≤ u.card * log z) :
    prob A C p ≤ exp ((z-1)*mu A C - b) := by
  classical
  rw [prob_eq, exp_sub, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ (moment ha hc hz.le)
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun u _ _ => mul_nonneg (mass_nonneg _ _ _) (by positivity)))
  intro u hu
  have e := exp_le_exp.mpr (h u (mem_filter.mp hu).2)
  rw [exp_nat_mul, exp_log hz] at e
  exact mul_le_mul_of_nonneg_left e (mass_nonneg _ _ _)

def width (A C : ℕ) := log C - log A

theorem width_nonneg (ha : 1 ≤ A) (hc : A ≤ C) : 0 ≤ width A C :=
  sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hc))

theorem lower_loss (ha : 1 ≤ A) (hc : A ≤ C) (hw : w ≤ width A C) (hw' : 0 ≤ w) :
    prob A C (fun u => (u.card:ℝ) < 0.75*w) ≤ exp (0.25-0.034*w) := by
  have l := log_three_quarters
  refine (count_threshold (b := 0.75*w * log 0.75) ha hc
    (by norm_num : (0:ℝ) < 0.75) _ (fun u h => mul_le_mul_of_nonpos_right h.le
      (by linarith))).trans (exp_le_exp.mpr ?_)
  have b := (mu_bounds ha hc).1
  unfold width at hw
  linarith [mul_le_mul_of_nonneg_left l.1 hw']

theorem upper_loss (ha : 1 ≤ A) (hc : A ≤ C) (hw : width A C ≤ w) :
    prob A C (fun u => 1.30*w < (u.card:ℝ)) ≤ exp (-0.038*w) := by
  have l := log_thirteen_tenths
  refine (count_threshold (b := 1.30*w * log 1.30) ha hc
    (by norm_num : (0:ℝ) < 1.30) _ (fun u h => mul_le_mul_of_nonneg_right h.le
      (by linarith))).trans (exp_le_exp.mpr ?_)
  have b := (mu_bounds ha hc).2
  have hw' := (width_nonneg ha hc).trans hw
  unfold width at hw
  linarith [mul_le_mul_of_nonneg_left l hw']

theorem log_product_upper (ha : 1 ≤ A) (h : u ∈ words A C) :
    log (product u : ℝ) ≤ u.card * log C := by
  have h1 := words_sub ha h
  have h2 := product_pos h1
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast product_le h1)

theorem count_split (hy : A ≤ Y) (hc : Y ≤ C) (hu : u ∈ words A C) :
    (u.card:ℝ) = (u ∩ Ico A Y).card + ((u ∩ Ico Y C).card:ℝ) := by
  have h := adjacent_disjoint (mem_words.mpr (inter_subset_right (s₁ := u) (s₂ := Ico A Y)))
    (mem_words.mpr (inter_subset_right (s₁ := u) (s₂ := Ico Y C)))
  rw [← Nat.cast_add, ← card_union_of_disjoint h,
    ← inter_union_distrib_left, Ico_union_Ico_eq_Ico hy hc, inter_eq_left.mpr (mem_words.mp hu)]

end

end Paper
end PierceResidues
