module

public import PierceTheorems

/-!
# The two explicit exceptional-set conclusions after Theorem 1.1
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {x L S c : ℝ} {s : Finset ℕ}

theorem short_equiv (N : ℕ) (x : ℝ) (s : Finset ℕ) (h : 0 ≤ x) :
    short N ⌊x⌋₊ s = s.filter (fun m => (len N m:ℝ) ≤ x) := by
  exact filter_congr fun _ _ => Nat.le_floor_iff h

theorem tail_real (hs : Grid N s) (hx : 0 ≤ x) (hu : x ≤ log N / (100*log (log N)))
    (hc : 0 < c) (hC : 0 < M)
    (h : ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ log N / (100*log (log N)) →
      freq N j s ≤ M * exp (-c*(log N / j))) :
    (↑(s.filter fun m => (len N m:ℝ) ≤ x).card:ℝ) / s.card ≤ M * exp (-c*(log N / x)) := by
  rw [← short_equiv N x s hx]
  have hj := Nat.floor_le hx
  by_cases ht : 1 ≤ ⌊x⌋₊
  · refine (h _ ht (hj.trans hu)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (log_natCast_nonneg _)
      (Nat.cast_pos.mpr ht) hj) hc.le
  have he : short N ⌊x⌋₊ s = ∅ := by
    refine eq_empty_of_forall_notMem fun m hm => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    exact ht ((len_pos N (mem_Icc.mp (hs.sub h1)).1).trans_le h2)
  rw [he,card_empty,Nat.cast_zero,zero_div]
  positivity

theorem root_tail (ha : 0 < M) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ s, Grid N s →
      (↑(s.filter fun m => (len N m:ℝ) ≤ M*√(log N)).card:ℝ) / s.card ≤
        K * exp (-c * √(log N)) := by
  obtain ⟨c,K,hc,hK,h⟩ := main
  refine ⟨c/M,K,by positivity,hK,?_⟩
  filter_upwards [h,sqrt_log_large (100*M),loglogN_top.eventually (eventually_gt_atTop 0),
    logN_top.eventually (eventually_gt_atTop 0)] with N hn h1 h2 h3 s hs
  have hu : M*√(log N) ≤ log N/(100*log (log N)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (log N)),sq_sqrt h3.le]
  refine (tail_real hs (by positivity) hu hc hK (hn.2.2 s hs)).trans (le_of_eq ?_)
  have he : log N / (M*√(log N)) = √(log N)/M := by
    rw [div_eq_div_iff (by positivity) ha.ne']
    linarith [congrArg (M * ·) (sq_sqrt h3.le)]
  rw [he]
  ring_nf

theorem log_power_tail (hb : 0 < b) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ s, Grid N s →
      (↑(s.filter fun m => (len N m:ℝ) ≤ d*(log N/log (log N))).card:ℝ) / s.card ≤
        K * (log N)^(-b) := by
  obtain ⟨c,K,hc,hK,h⟩ := main
  let d := min (1/100) (c/b)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,K,hd,hK,?_⟩
  filter_upwards [h,loglogN_top.eventually (eventually_gt_atTop 0),
    logN_top.eventually (eventually_gt_atTop 0)] with N hn hs hl s hg
  have hu : d*(log N/log (log N)) ≤ log N/(100*log (log N)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) (le_of_eq ?_)
    ring
  refine (tail_real hg (by positivity) hu hc hK (hn.2.2 s hg)).trans ?_
  rw [rpow_def_of_pos hl,mul_comm (log (log N))]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK.le
  rw [neg_mul,neg_mul,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : d*b ≤ c := (le_div_iff₀ hb).mp (min_le_right ..)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he hl.le)
  field_simp


end

end Paper
end PierceResidues
