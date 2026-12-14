module

public import PierceTilt
public import PierceIntervals

/-!
# The denominator budget on every real prefix

Taking the product over individual gcds only overestimates the gcd of a
word. In the generating function the excess of the tilted sum over its
unweighted value suffices.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X M A : ℕ} {z L S : ℝ}

theorem moment_product (ha : 1 ≤ A) (hx : A ≤ X) (f : ℕ → ℝ)
    (hp : ∀ a ∈ Ico A X, 1 ≤ f a) :
    ∑ u ∈ words A X, mass A X u * ∏ a ∈ u, f a ≤
      exp (∑ a ∈ Ico A X, (f a - 1) / a) := by
  rw [generating ha hx, exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro a h
    have := sub_nonneg.mpr (hp a h)
    positivity
  · intro a h
    have ap := ha.trans (mem_Ico.mp h).1
    rw [add_comm]
    exact (add_le_add_left (div_le_div_of_nonneg_left (sub_nonneg.mpr (hp a h))
      (by positivity) (le_add_of_nonneg_right zero_le_one)) _).trans (Real.add_one_le_exp _)

theorem gcd_product (N : ℕ) (u : Finset ℕ) :
    Nat.gcd N (product u) ∣ ∏ a ∈ u, Nat.gcd N a := by
  unfold product
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul_left _ ih)

theorem log_gain (hn : 0 < N) (hm : 0 < M) (hd : M ∣ N) (u : Finset ℕ) :
    log (gain M u : ℝ) ≤ ∑ a ∈ u, log (Nat.gcd N a : ℝ) := by
  have hpos (a : ℕ) : 0 < Nat.gcd N a := Nat.gcd_pos_of_pos_left _ hn
  have h : gain M u ≤ ∏ a ∈ u, Nat.gcd N a := Nat.le_of_dvd
    (Finset.prod_pos (fun a _ => hpos a))
    ((Nat.gcd_dvd_gcd_of_dvd_left _ hd).trans (gcd_product N u))
  rw [← Real.log_prod (fun a _ => (show (0:ℝ) < Nat.gcd N a by exact_mod_cast hpos a).ne'),
    ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast gain_pos hm _) (by exact_mod_cast h)

theorem excess_weight (hn : 0 < N) (hl : 1 ≤ log N) (hs : 7 ≤ log (log N))
    (hx : 1 ≤ X) :
    ∑ a ∈ Ico 1 X, (exp (1/(6*log (log N)) * log (Nat.gcd N a : ℝ)) - 1) / a ≤ 1 + log X := by
  let t := 1/(6*log (log N))
  have ht : 0 ≤ t := by
    have : 0 < log (log N) := by linarith
    unfold t
    positivity
  have h0 := tilt_zero N hx
  have h1 := tilt_step hn ht ht le_rfl (rate_small hl hs) (by
    rw [sub_zero]
    have : 0 < log (log N) := by linarith
    unfold t
    field_simp
    norm_num) X
  have b : tilt N X t - tilt N X 0 ≤ 1 + log X := by linarith
  rw [tilt, tilt, ← sum_sub_distrib] at b
  simp only [gcdWeight, zero_mul, exp_zero, ← sub_div] at b
  refine le_trans ?_ b
  refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Icc_self) ?_
  intro a _ _
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg ht (log_natCast_nonneg _)))) (by positivity)

theorem gain_moment (hn : 0 < N) (hm : 0 < M) (hd : M ∣ N) (hl : 1 ≤ log N)
    (hs : 7 ≤ log (log N)) (hx : 1 ≤ X) :
    ∑ u ∈ words 1 X, mass 1 X u * exp (1/(6*log (log N)) * log (gain M u : ℝ)) ≤
      exp (1+log X) := by
  let t := 1/(6*log (log N))
  have hs' : 0 < log (log N) := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  let f (a : ℕ) := exp (t * log (Nat.gcd N a : ℝ))
  have b := moment_product le_rfl hx f (fun a _ => one_le_exp_iff.mpr
    (mul_nonneg ht (log_natCast_nonneg _)))
  refine le_trans (sum_le_sum ?_) (b.trans (exp_le_exp.mpr (excess_weight hn hl hs hx)))
  intro u _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ _)
  unfold f
  rw [← exp_sum, ← mul_sum]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_gain hn hm hd u) ht)


theorem gain_budget_arithmetic (hs : 0 < S) (hl : 1000*S ≤ L)
    {x : ℝ} (hx : x ≤ L/(96*S)) :
    1+x - 1/(6*S)* (0.09*L) ≤ -L/(1000*S) := by
  rw [le_div_iff₀ (by positivity)] at hx
  field_simp
  linarith

/-- Probability cost for the large-gcd cut on any prefix. -/
theorem gain_budget (hn : 0 < N) (hm : 0 < M) (hd : M ∣ N)
    (hl : 1 ≤ log N) (hs : 7 ≤ log (log N)) (hk : 1000*log (log N) ≤ log N)
    (hx : 1 ≤ X) (hr : log X ≤ log N/(96*log (log N))) :
    ∑ u ∈ words 1 X with 0.09*log N < log (gain M u : ℝ), mass 1 X u ≤
      exp (-log N/(1000*log (log N))) := by
  have hs' : 0 < log (log N) := by linarith
  refine le_trans ?_ (exp_le_exp.mpr (gain_budget_arithmetic hs' hk hr))
  rw [exp_sub, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ (gain_moment hn hm hd hl hs hx)
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (mass_nonneg _ _ _) (exp_pos _).le))
  · intro u hu
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.le
        (by positivity : 0 ≤ 1/(6*log (log N))))) (mass_nonneg _ _ _)


theorem prefix_loss (hn : 0 < N) (hm : 0 < M) (hd : M ∣ N) (hg : 0.99*log N ≤ log M)
    (hl : 1 ≤ log N) (hs : 7 ≤ log (log N)) (hk : 1000*log (log N) ≤ log N)
    (ha : 1 ≤ A) (hax : A ≤ X) (hr : cutoffRange N X) :
    ∑ u ∈ words 1 A with ¬ 0.90*log N ≤ log (after M u : ℝ), mass 1 A u ≤
      exp (-log N/(1000*log (log N))) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mass_nonneg _ _ _))
    (gain_budget hn hm hd hl hs hk ha ((log_le_log (by positivity) (by exact_mod_cast hax)).trans hr.2))
  intro u hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨a, ?_⟩
  have pg := gain_pos hm u
  have pa := after_pos hm u
  have h : log (gain M u : ℝ) + log (after M u : ℝ) = log M := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, gain_mul_after]
  linarith

end

end Paper
end PierceResidues
