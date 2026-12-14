module

public import PierceFirstGroup

/-!
# The first local residue comparison at an absolute exponential rate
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

theorem Head.first_pair (h : Head N D ξ t) (hD : Spacious D) (hn : 0 < n) (hd : n ∣ N)
    (ht : 0.1*√(log N) ≤ t) (hc : log (↑(D^k):ℝ) = t) (hy : log (↑(D^i):ℝ) = 0.95*t)
    (hi : i ≤ k) :
    residuePair N D n 1 (D^i) (D^k) (exp (-localRate ξ*√(log N)))
      (exp (-localRate ξ*√(log N))) := by
  obtain ⟨F,hf⟩ := h.full_prefix hn hd hc i
  have s := h.bins t h.whole
  obtain ⟨P⟩ := tile_cells s.toScale h.base hi (by linarith [s.time]) hc.le
  have loss := h.losses hn hd ht (by linarith [s.time]) P hf
  have g := h.groups hd hc hy P hf
  have he : exp (0.00005*width 1 (D^k) + -0.009*t) ≤
      exp (-localRate ξ*√(log N)) := by
    rw [exp_le_exp,width,Nat.cast_one,log_one,hc]
    linarith [mul_le_mul_of_nonneg_right (localRate_le h.toTiny) (sqrt_nonneg (log N)),s.time]
  have hp := P.pos.trans_le P.order
  have key := finish_pair (l := 0) (i := i) (j := k) hD hn (space_pos 1 hp) (Nat.zero_le _) hi
    (fun _ hu ha => by rw [pow_zero] at hu ha; exact allowed_product Nat.zero_lt_one hp hu ha)
    (δ := exp (-localRate ξ*√(log N))) (P := under F (0.000001*t)) (S := P.clean) (by rw [pow_zero]; exact loss)
    (t := -0.009*t) (by rw [pow_zero]; exact g)
    (E := exp (-localRate ξ*√(log N))) (by rw [pow_zero]; exact he)
  rwa [pow_zero] at key

theorem first_est (hx : Tiny ξ) (hd : Spacious D) :
    ∀ᶠ N : ℕ in atTop, firstEst N D (localRate ξ) := by
  filter_upwards [head_eventually hx hd.1,eventually_gt_atTop 0] with N h hn r n hv ht _
  refine (h _ ht).first_pair hd (Nat.pos_of_dvd_of_pos hv hn) hv ht rfl ?_ (by omega)
  rw [level_eq,level_eq,level_mul,level_mul]
  push_cast
  ring

theorem initial_estimate : InitialEstimate := by
  obtain ⟨D,hd⟩ := spacious_eventually.exists
  have hx : Tiny 0.000000000000001 := ⟨by norm_num,le_rfl⟩
  exact ⟨_,hx,D,hd,first_est hx hd⟩


end

end Paper
end PierceResidues
