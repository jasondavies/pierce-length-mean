module

public import PierceTheorems

/-!
# The wider tail range and the limiting lower bound before weakening to 1/100
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

/-- The proof of Theorem 1.1 in fact gives the displayed tail through L/(99 S). -/
theorem tail_margin :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ s, Grid N s →
      ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ log N/(99*log (log N)) →
        freq N j s ≤ K * exp (-c * (log N / j)) := by
  obtain ⟨D,_,c,C,hc,hC,cmp⟩ := comparison
  refine ⟨rate c,shortConstant + (exp 0.01 + C),rate_pos hc,
    add_pos shortConstant_pos (by positivity),?_⟩
  filter_upwards [cmp, eventually_ge_atTop 1, logN_top.eventually (eventually_ge_atTop 160000),
    loglogN_top.eventually (eventually_gt_atTop 0)] with N law hN hl hs s h j hj h'
  exact all_tail (D := D) hN h hc hC hl hs hj h' (fun X hx => ((law X hx).1 s h).1)

/-- The (1−o(1)) factor holds uniformly on the two grids. -/
theorem mean_margin {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s, Grid N s →
      (1-ε) * (log N / (99*log (log N))) ≤ meanOn N s := by
  obtain ⟨c,K,hc,hK,h⟩ := tail_margin
  have top := (loglogN_top.const_mul_atTop (by norm_num : (0:ℝ) < 99)).const_mul_atTop hc
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp top).const_mul K
  rw [mul_zero] at lim
  have e : ∀ᶠ N : ℕ in atTop, K * exp (-c * (99*log (log N))) ≤ min 1 ε := by
    simpa only [Function.comp_def,neg_mul] using lim.eventually_le_const (lt_min zero_lt_one he)
  filter_upwards [h,e,eventually_range,eventually_ge_atTop 1,
    loglogN_top.eventually (eventually_gt_atTop 0)]
    with N hN he' hr hn hs s hg
  let k := ⌊log N / (99 * log (log N))⌋₊
  have hk : 1 ≤ k := Nat.floor_pos.mpr hr
  have hq : (k:ℝ) ≤ log N / (99 * log (log N)) := Nat.floor_le (by linarith)
  have hw : 99*log (log N) ≤ log N / k :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hq)
  have hv : freq N k s ≤ min 1 ε :=
    (hN s hg k hk hq).trans ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw (by linarith))) hK.le).trans he')
  obtain ⟨hv1,hv2⟩ := le_min_iff.mp hv
  refine le_trans ?_ (mean_lower (hg.pos hn) N k)
  exact mul_le_mul (by linarith) (Nat.lt_floor_add_one _).le (by linarith) (by linarith)

end

end Paper
end PierceResidues
