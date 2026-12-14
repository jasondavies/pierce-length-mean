module

public import PierceFirst

/-!
# The first and later estimates in Section 6.3, with separate bounds for discarded mass
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {t : ℝ} {i k : ℕ}

/-- Equation (6.4) after summing the norms over the output records. The omitted
real probability has its own rate. -/
theorem Head.first_norm (h : Head N D ξ t) (hD : Spacious D) (hn : 0 < n) (hd : n ∣ N)
    (ht : 0.1*√(log N) ≤ t) (hc : log (↑(D^k):ℝ) = t) (hy : log (↑(D^i):ℝ) = 0.95*t)
    (hi : i ≤ k) :
    residuePair N D n 1 (D^i) (D^k) (exp (-localRate ξ*√(log N))) (exp (-0.001*t)) := by
  obtain ⟨F,hf⟩ := h.full_prefix hn hd hc i
  have s := h.bins t h.whole
  obtain ⟨P⟩ := tile_cells s.toScale h.base hi (by linarith [s.time]) hc.le
  have loss := h.losses hn hd ht (by linarith [s.time]) P hf
  have g := h.groups hd hc hy P hf
  have he : exp (0.00005*width 1 (D^k) + -0.009*t) ≤ exp (-0.001*t) := by
    rw [exp_le_exp,width,Nat.cast_one,log_one,hc]
    linarith [s.time]
  have hp := P.pos.trans_le P.order
  have key := finish_pair (l := 0) (i := i) (j := k) hD hn (space_pos 1 hp) (Nat.zero_le _) hi
    (fun _ hu ha => by rw [pow_zero] at hu ha; exact allowed_product Nat.zero_lt_one hp hu ha)
    (δ := exp (-localRate ξ*√(log N))) (P := under F (0.000001*t)) (S := P.clean)
    (by rw [pow_zero]; exact loss)
    (t := -0.009*t) (by rw [pow_zero]; exact g)
    (E := exp (-0.001*t)) (by rw [pow_zero]; exact he)
  rwa [pow_zero] at key

/-- One choice of constants works for both (6.4) and (6.5). -/
theorem comparison_norms (hξ : Tiny ξ) (hD : Spacious D) :
    ∀ᶠ N : ℕ in atTop, ∀ X, cutoffRange N X → ∀ p : Schedule D X (log N) (log (log N)),
      ∀ n : ℕ, n ∣ N →
      let loss := exp (-localRate ξ*√(log N))
      residuePair N D n 1 (p.A 0) p.R loss (exp (-0.001*log p.R)) ∧
      ∀ i < p.k, residuePair N D n (p.A i) (p.A (i+1)) (p.C i) loss
        (exp (-0.033 * level D p.m)) := by
  filter_upwards [eventually_gt_atTop 0,head_eventually hξ hD.1,later_est hξ hD] with
    N hn hf hl X _ p n hd
  have h := hf _ p.first_scale.1
  constructor
  · refine h.first_norm hD (Nat.pos_of_dvd_of_pos hd hn) hd p.first_scale.1 rfl ?_ ?_
    · rw [Schedule.R,Nat.add_zero,level_eq,level_eq,level_mul,level_mul]
      push_cast
      ring
    omega
  intro i hi
  have hx := (log_le_log (Nat.cast_pos.mpr
    (((p.posA i).trans (p.order i hi).1).trans (p.order i hi).2.1))
    (Nat.cast_le.mpr (p.order i hi).2.2)).trans p.room.small
  have hw : 32*log (log N) ≤ level D p.m :=
    le_trans (le_add_of_nonneg_right (div_nonneg (log_natCast_nonneg _)
      (mul_nonneg (by norm_num) (log_natCast_nonneg _)))) p.mlo
  exact hl (19*p.r+i) p.m n hd (p.big_scale i) (hx.trans (by linarith [log_natCast_nonneg N]))
    (p.close_scale i) hw

end

end Paper
end PierceResidues
