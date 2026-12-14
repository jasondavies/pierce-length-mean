module

public import PierceGridCoupling

/-!
# Upper tails in a whole or a partial histogram cell
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {z k S : ℝ} {i : ℕ}

theorem hist_piece (hd : 2 ≤ D) (hu : u ∈ words 1 X) (i : ℕ) :
    hist D u i = (u ∩ Ico (D^i) (min X (D^(i+1)))).card := by
  rw [hist_explicit hd hu]
  congr 1
  ext a
  have ha (h : a ∈ u) : a < X := (mem_Ico.mp (mem_words.mp hu h)).2
  simp only [mem_filter,mem_inter,mem_Ico,lt_min_iff]
  tauto

theorem hist_mean (hd : 2 ≤ D) (hi : D^i ≤ X) :
    mu (D^i) (min X (D^(i+1))) ≤ log D := by
  have hp : 0 < D := by omega
  have h0 := Nat.one_le_pow i D hp
  have hl := le_min hi (Nat.pow_le_pow_right hp (Nat.le_succ i))
  refine (mu_bounds h0 hl).2.trans ?_
  have he := log_le_log (Nat.cast_pos.mpr (h0.trans hl)) (Nat.cast_le.mpr (min_le_right X (D^(i+1))))
  rw [level_eq,level_succ] at he
  rw [level_eq]
  linarith

theorem hist_chernoff (hd : 2 ≤ D) (hi : D^i ≤ X) (hz : 1 ≤ z) (k : ℝ) :
    prob 1 X (fun u => k < (hist D u i:ℝ)) ≤ exp ((z-1)*log D - k*log z) := by
  have hp : 0 < D := by omega
  have h0 := Nat.one_le_pow i D hp
  have hl := le_min hi (Nat.pow_le_pow_right hp (Nat.le_succ i))
  let f (v : Finset ℕ) := k < (v.card:ℝ)
  refine le_trans (prob_mono (q := fun u => f (u ∩ Ico (D^i) (min X (D^(i+1)))))
    (fun _ hu => by rw [hist_piece hd hu]; exact id)) ?_
  rw [prob_inside Nat.zero_lt_one h0 hl (min_le_left ..)]
  refine le_trans (count_threshold h0 hl (zero_lt_one.trans_le hz) f
    (fun _ h => mul_le_mul_of_nonneg_right (le_of_lt h) (log_nonneg hz))) (exp_le_exp.mpr ?_)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (hist_mean hd hi) (sub_nonneg.mpr hz)) le_rfl

theorem hist_upper (hd : 2 ≤ D) (hi : D^i ≤ X) (hk : 1+log D < k) :
    prob 1 X (fun u => k < (hist D u i:ℝ)) ≤ exp (k * log (exp 1*(1+log D)/k)) := by
  have hp := log_natCast_nonneg D
  have hk' : 0 < k := by linarith
  have ht : 0 < 1+log D := by linarith
  have hz : 1 ≤ k/(1+log D) := (one_le_div ht).mpr hk.le
  refine (hist_chernoff hd hi hz k).trans (exp_le_exp.mpr ?_)
  have he : (k/(1+log D)-1)*log D ≤ k := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (show (0:ℝ) ≤ 1 by norm_num) : log D ≤ 1+log D) (sub_nonneg.mpr hz)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at h
    linarith
  rw [log_div hk'.ne' ht.ne',log_div (by positivity) hk'.ne',log_mul (by positivity) ht.ne',log_exp]
  linarith

def overflow (D X : ℕ) (k : ℝ) (u : Finset ℕ) :=
  ∃ i ∈ range (Nat.log D X+1), k < (hist D u i:ℝ)

theorem overflow_bound (hd : 2 ≤ D) (hx : 1 ≤ X) (hz : 1 ≤ z) (k : ℝ) :
    prob 1 X (overflow D X k) ≤ (2 * log X+1)*exp ((z-1)*log D - k*log z) := by
  refine le_trans (prob_any (range (Nat.log D X+1))
    (fun i u => k < (hist D u i:ℝ)) 1 X) ?_
  refine le_trans (sum_le_sum fun i hi => hist_chernoff hd
    ((Nat.pow_le_pow_right (show 0 < D by omega)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.pow_log_le_self D (by omega : X ≠ 0))) hz k) ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have h := (level_cutoff hd hx).1
  rw [level] at h
  linarith [mul_le_mul_of_nonneg_left (cutoff_log hd) (Nat.cast_nonneg (α := ℝ) (Nat.log D X))]


end

end Paper
end PierceResidues
