module

public import PierceCleanLoss

/-!
# The later two-interval comparisons on the complete logarithmic range
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem clean_groups (s : BinScale N ξ T) (hd : n ∣ N)
    (P : Tiling D ξ T A Y) (U : Tiling D ξ T Y C) :
    GroupEstimate N D n A Y C (spaceSize A C) P.clean U.clean
      (exp (5.59 * log T + -0.21*width Y C)) := by
  intro hn ω z hz k j h
  have hq := shade_le hz D
  have hc := U.pos.trans_le U.order
  have hl : 2 ≤ T := by linarith [s.large]
  have ht : C^(k+j) ≤ spaceSize A C := Nat.pow_le_pow_right hc (Nat.le_floor h.1)
  rw [P.clean_batch hq,U.clean_batch hq,exp_add]
  exact ((P.window _ hq).centered_batch (U.window _ hq) rfl ω s.toOrderScale hn hd
    (space_bound A U.top hl) ht (h.count U.top hl) hq (P.tint hz) (U.tint hz)).trans
      (mul_le_mul_of_nonneg_left (decay_geometric h.2) (poly_pos ..).le)

def localRate (ξ : ℝ) := 0.0000000001*nu ξ

theorem localRate_pos (h : Tiny ξ) : 0 < localRate ξ :=
  mul_pos (by norm_num) (nu_pos h)

theorem localRate_le (h : Tiny ξ) : localRate ξ ≤ 0.0001 := by
  unfold localRate nu
  linarith [h.sizes.1,h.sizes.2,h.small]

theorem later_pair {i m : ℕ} (hD : Spacious D) (hn : 0 < n) (hd : n ∣ N)
    (s : BinScale N ξ T) (ht : log (↑(D^(i+1+m)) : ℝ) = T)
    (h1 : 0.09*√(log N) ≤ T) (h2 : T ≤ log N) (h3 : 0.90*T ≤ log (↑(D^i) : ℝ))
    (h4 : 32*log (log N) ≤ level D m) (h5 : log D ≤ 32*log (log N)) :
    residuePair N D n (D^i) (D^(i+1)) (D^(i+1+m))
      (exp (-localRate ξ*√(log N))) (exp (-0.033 * level D m)) := by
  have hy : i ≤ i+1 := Nat.le_succ _
  have hc : i+1 ≤ i+1+m := Nat.le_add_right ..
  have h6 := level_mono hy D
  have h7 := level_mono hc D
  simp only [← level_eq] at h6 h7
  rw [show (0.90:ℝ) = 0.9 by norm_num] at h3
  obtain ⟨P⟩ := tile_cells s.toScale hD.1 hy h3 (h7.trans ht.le)
  obtain ⟨U⟩ := tile_cells s.toScale hD.1 hc (h3.trans h6) ht.le
  have hp := U.pos.trans_le U.order
  refine finish_pair hD hn (space_pos _ hp) hy hc (fun _ hu ha => allowed_product P.pos hp hu ha)
    ?_ (clean_groups s hd P U) ?_
  · refine (combine_loss hn P.pos P.order U.order (P.clean_loss s hd)
      (fun _ _ h => U.clean_loss s (h.trans hd))).trans ?_
    have hx := nu_pos s.toTiny
    refine (s.add (r := -4*nu ξ) (by linarith) (by linarith)).trans ?_
    rw [growth,exp_le_exp,localRate]
    nlinarith [mul_le_mul_of_nonneg_left h1 hx.le,sqrt_nonneg (log N)]
  · rw [exp_le_exp,level_width,width,level_eq,level_eq,level_add,level_succ]
    have hz : 0 ≤ level D m := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg D)
    linarith [log_le_log s.time h2]


end

end Paper
end PierceResidues
