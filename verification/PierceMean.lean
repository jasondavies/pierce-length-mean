module

public import PierceStatements

/-!
# Deduction of Theorem 1.1 from Theorem 1.2

The hypotheses of the final theorem are explicit. Only the marginal law of
the histogram is tested. We first prove the tail estimate through L/(99 S)
and then use that extra room to obtain the stated 1/100 in the means.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X D j : ℕ} {s : Finset ℕ} {c C L S : ℝ}

def rate (c : ℝ) : ℝ := min (1/320000) (c/2)

theorem rate_pos (hc : 0 < c) : 0 < rate c := lt_min (by norm_num) (by positivity)

theorem long_log_choice {t x : ℝ} (hL : 160000 ≤ L) (hS : 0 < S)
    (hp : 1 ≤ t) (hj : t ≤ L / (99 * S)) (h : L ≤ 16 * t ^ 2)
    (hl : 1.02 * t ≤ x) (hu : x ≤ 1.02 * t + 1) :
    x ≤ L / (96 * S) ∧ L / t / 16 ≤ x ∧ L / t ≤ 2 * (L / x) := by
  have ht : 100 ≤ t := by nlinarith
  have ht' : 0 < t := by linarith
  have hx : 0 < x := by linarith
  have hx' : x ≤ 1.03 * t := by linarith
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, ?_, ?_⟩
  · have b := (le_div_iff₀ (by positivity : (0 : ℝ) < 99 * S)).mp hj
    nlinarith [mul_le_mul_of_nonneg_right hx' hS.le]
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16), div_le_iff₀ ht']
    nlinarith
  · rw [← mul_div_assoc, div_le_div_iff₀ ht' hx]
    nlinarith [mul_le_mul_of_nonneg_left hx' (by linarith : 0 ≤ L)]

theorem rate_le (c : ℝ) {t x : ℝ} (ht : 0 ≤ t) (hx : t / 16 ≤ x) :
    rate c * t ≤ x / 20000 := by
  have h : rate c ≤ 1/320000 := min_le_left _ _
  linarith [mul_le_mul_of_nonneg_right h ht]

theorem long_tail (hs : Grid N s) (hc : 0 < c) (hC : 0 < C)
    (hL : 160000 ≤ log (N : ℝ)) (hS : 0 < log (log (N : ℝ)))
    (hj : 1 ≤ j) (hj' : (j : ℝ) ≤ log (N : ℝ) / (99 * log (log (N : ℝ))))
    (h : log (N : ℝ) ≤ 16 * (j : ℝ)^2)
    (cmp : ∀ X, cutoffRange N X →
      distanceLE (gridLaw N D X s) (modelLaw N D X)
        (C * exp (-c * (log (N : ℝ) / log (X : ℝ))))) :
    freq N j s ≤ (exp 0.01 + C) * exp (-rate c * (log (N : ℝ) / j)) := by
  let X := ⌈exp (1.02 * j)⌉₊
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hX, h1, h2⟩ := round_cut (by positivity : (0 : ℝ) < 1.02 * j)
  have ok : 1 ≤ X := le_trans (by decide) hX
  obtain ⟨bound, small, large⟩ := long_log_choice hL hS hj1 hj' h h1 h2
  have ht : 0 ≤ log (N : ℝ) / j := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  refine (count_test ok hs.sub (cmp X ⟨hX, bound⟩) j).trans ?_
  rw [add_mul]
  refine add_le_add ((small_count ok j h1).trans ?_) (mul_le_mul_of_nonneg_left ?_ hC.le)
  · rw [← Real.exp_add, Real.exp_le_exp]
    unfold X
    linarith [rate_le c ht small]
  · rw [Real.exp_le_exp]
    unfold X
    linarith [mul_le_mul_of_nonneg_left large hc.le,
      mul_le_mul_of_nonneg_right (show rate c ≤ c/2 from min_le_right _ _) ht]

theorem all_tail (hN : 1 ≤ N) (hs : Grid N s) (hc : 0 < c) (hC : 0 < C)
    (hL : 160000 ≤ log (N : ℝ)) (hS : 0 < log (log (N : ℝ)))
    (hj : 1 ≤ j) (hj' : (j : ℝ) ≤ log (N : ℝ) / (99 * log (log (N : ℝ))))
    (cmp : ∀ X, cutoffRange N X →
      distanceLE (gridLaw N D X s) (modelLaw N D X)
        (C * exp (-c * (log (N : ℝ) / log (X : ℝ))))) :
    freq N j s ≤ (shortConstant + (exp 0.01 + C)) * exp (-rate c * (log (N : ℝ) / j)) := by
  have hp := shortConstant_pos
  rcases le_total (16 * (j : ℝ)^2) (log (N : ℝ)) with h | h
  · refine (short_tail hN hs hj h).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity))
    have ht : 0 ≤ log (N : ℝ) / j := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_right (show rate c ≤ 1/320000 from min_le_left _ _) ht]
  · exact (long_tail hs hc hC hL hS hj hj' h cmp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) (by positivity))


/-- Each start outside the short tail has length at least j + 1. -/
theorem mean_lower (hpos : 0 < (s.card : ℝ)) (N j : ℕ) :
    (1 - freq N j s) * (j + 1 : ℝ) ≤ meanOn N s := by
  have b : ∑ m ∈ s, ((1 : ℝ) - if len N m ≤ j then 1 else 0) * (j + 1 : ℝ) ≤
      ∑ m ∈ s, (len N m : ℝ) := by
    refine sum_le_sum fun m _ => ?_
    split
    next h => simp
    next h =>
      rw [sub_zero, one_mul]
      exact_mod_cast Nat.lt_of_not_ge h
  rw [← sum_mul, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one] at b
  rw [freq, short, meanOn, ← div_self hpos.ne', ← sub_div, div_mul_eq_mul_div, div_self hpos.ne']
  exact div_le_div_of_nonneg_right b hpos.le

theorem from_tail (hpos : 0 < (s.card : ℝ)) (hL : 0 < L) (hS : 0 < S)
    (hr : 1 ≤ L / (99 * S)) (hc : 0 < c) (hC : 0 < C)
    (hsmall : C * exp (-c * (99 * S)) ≤ 1/100)
    (h : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ L / (99 * S) →
      freq N j s ≤ C * exp (-c * (L / j))) :
    L / (100 * S) ≤ meanOn N s := by
  let k := ⌊L / (99 * S)⌋₊
  have hk : 1 ≤ k := Nat.floor_pos.mpr hr
  have hk' : (k : ℝ) ≤ L / (99 * S) := Nat.floor_le (by positivity)
  have hk0 : (0 : ℝ) < k := by positivity
  have hq : 99 * S ≤ L / k :=
    (le_div_iff₀ hk0).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hk')
  have he : freq N k s ≤ 1/100 :=
    (h k hk hk').trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hq (by linarith))) hC.le).trans hsmall)
  refine le_trans ?_ (mean_lower hpos N k)
  rw [show L / (100 * S) = (1 - 1/100) * (L / (99 * S)) by ring]
  exact mul_le_mul (by linarith) (Nat.lt_floor_add_one _).le (by positivity) (by linarith)

theorem logN_top : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglogN_top : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp logN_top

theorem eventually_range :
    ∀ᶠ N : ℕ in atTop, 1 ≤ log (N : ℝ) / (99 * log (log (N : ℝ))) := by
  have little := Real.isLittleO_log_id_atTop.def (by norm_num : (0 : ℝ) < 1/99)
  filter_upwards [logN_top.eventually little, loglogN_top.eventually (eventually_gt_atTop 0)]
    with N b hs
  simp only [id, Real.norm_eq_abs, abs_of_pos hs, abs_of_nonneg (Real.log_natCast_nonneg N)] at b
  exact (one_le_div (by positivity)).mpr (by linarith)

theorem eventually_small (hc : 0 < c) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * exp (-c * (99 * log (log (N : ℝ)))) ≤ 1/100 := by
  have top := (loglogN_top.const_mul_atTop (by norm_num : (0 : ℝ) < 99)).const_mul_atTop hc
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp top).const_mul C
  rw [mul_zero] at lim
  simpa only [Function.comp_def, neg_mul] using
    lim.eventually_le_const (by norm_num : (0 : ℝ) < 1/100)

/-- Theorem 1.1 follows from the law comparison in Theorem 1.2. -/
theorem main_of_comparison (comparison : Comparison) : Main := by
  obtain ⟨D, _, c, C, hc, hC, cmp⟩ := comparison
  let K := shortConstant + (exp 0.01 + C)
  have hK : 0 < K := add_pos shortConstant_pos (by positivity)
  have hr := rate_pos hc
  refine ⟨rate c, K, hr, hK, ?_⟩
  filter_upwards [cmp, eventually_ge_atTop 1, logN_top.eventually (eventually_ge_atTop 160000),
    loglogN_top.eventually (eventually_gt_atTop 0), eventually_range, eventually_small hr K]
    with N law hN hl hs hg hk
  have tail (s) (h : Grid N s) (j : ℕ) (hj : 1 ≤ j)
      (hj' : (j : ℝ) ≤ log (N : ℝ) / (99 * log (log (N : ℝ)))) :
      freq N j s ≤ K * exp (-rate c * (log (N : ℝ) / j)) :=
    all_tail (D := D) hN h hc hC hl hs hj hj' (fun X hx => ((law X hx).1 s h).1)
  have mn (s) (h : Grid N s) :=
    from_tail (h.pos hN) (by linarith : 0 < log (N : ℝ)) hs hg hr hK hk (tail s h)
  rw [Q_eq]
  refine ⟨mn _ (.inl rfl), mn _ (.inr rfl), ?_⟩
  intro s h j hj hju
  exact tail s h j hj (hju.trans (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
    (by positivity) (by linarith)))

end

end Paper
end PierceResidues
