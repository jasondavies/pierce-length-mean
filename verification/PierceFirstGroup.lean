module

public import PierceMultiscale

/-!
# The centered estimate at the first junction
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


namespace Head

variable {t : ℝ} {F : Toll} (h : Head N D ξ t)
include h

theorem whole : poly t 0.1 ≤ t := by
  have he := (poly_le (by linarith [h.large] : 1 < t)).mpr
    (by norm_num : (0.1:ℝ) ≤ ↑(1:ℕ))
  rwa [poly_nat (by linarith [h.large]),pow_one] at he

theorem two : 2 ≤ exp (0.000000008*nu ξ*t) := by
  have hp := nu_pos h.toTiny
  exact le_trans (by linarith [h.cost.trans (mul_le_mul_of_nonneg_left h.whole (by positivity))])
    (add_one_le_exp _)

theorem groups (hd : n ∣ N) (hc : log C = t) (hy : log Y = 0.95*t)
    (P : Tiling D ξ t Y C) (hf : Buffered N D n (spaceSize 1 C) Y ξ t F) :
    GroupEstimate N D n 1 Y C (spaceSize 1 C) (under F (0.000001*t)) P.clean
      (exp (-0.009*t)) := by
  intro hn ω z hz k j hk
  let B := spaceSize 1 C
  let G := under F (0.000001*t)
  let f := batch n B (shade D z) ω 1 Y (atCount G k) (initialState hn B)
  have s := h.bins t h.whole
  have hp := P.pos.trans_le P.order
  have hb := space_pos 1 hp
  have ht : C^(k+j) ≤ B := Nat.pow_le_pow_right hp (Nat.le_floor hk.1)
  have hl : C^k * C^j ≤ B := by rwa [← pow_add]
  have hm : Y^k ≤ B := (Nat.pow_le_pow_left P.order _).trans (pow_inside hp (Nat.le_add_right ..) ht)
  have hw : width 1 C = t := by simp [width,hc]
  have hj := hk.1
  rw [hw] at hj
  have h1 : (k:ℝ) ≤ 1.30*t := (Nat.cast_le.mpr (Nat.le_add_right ..)).trans hj
  have h2 : (j:ℝ) ≤ t^20 := (Nat.cast_le.mpr (Nat.le_add_left ..)).trans
    (hk.count hc.le (by linarith [h.large]))
  have h3 : Carried (C^k) f := controlled_support hn _ _ _ P.order _
  have h4 : volume f ≤ exp (0.000001*t + 0.000000001 * log Y) :=
    hf.1 hn ω z hz k h1 hm _
  have h5 : Carried (C^k) (centered f) :=
    fun r => (h3 r).centered (Nat.one_le_pow _ _ hp)
  have h6 := P.clean_general hz s.toOrderScale hn hd ω le_rfl (by norm_num)
    (fun _ => Or.inr (center_nomass hb _)) (h.conductors h.whole hc) h5 hl h2
  have h7 := (center_volume hb f).trans (mul_le_mul h.two h4 (volume_pos f) (exp_pos _).le)
  refine h6.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h7 (growth_pos ..).le)
    (decay_geometric hk.2) (by positivity)
    (mul_nonneg (growth_pos ..).le (mul_nonneg (exp_pos _).le (exp_pos _).le))).trans ?_)
  rw [growth,← exp_add,← exp_add,← exp_add,exp_le_exp,width,hc,hy]
  have hg : 100*ξ + 0.000000008*nu ξ ≤ 0.0001 := by
    unfold nu
    linarith [h.sizes.1,h.sizes.2,h.small]
  linarith [mul_le_mul_of_nonneg_right hg s.time.le,s.time]

theorem losses (hn : 0 < n) (hd : n ∣ N) (ht : 0.1*√(log N) ≤ t)
    (hy : log Y ≤ t) (P : Tiling D ξ t Y C) (hf : Buffered N D n B Y ξ t F) :
    prob 1 C (fun u => ¬combineTests Y (under F (0.000001*t)) P.clean n u) ≤
      exp (-localRate ξ*√(log N)) := by
  have s := h.bins t h.whole
  refine (combine_loss hn Nat.zero_lt_one P.pos P.order (h.prefix_tail hy hf)
    (fun _ _ hd' => P.clean_loss s (hd'.trans hd))).trans ?_
  have hu := nu_pos h.toTiny
  have hg := (growth_le s.time).mpr
    (show -5*nu ξ ≤ -0.0000008*nu ξ by linarith)
  refine le_trans (add_le_add le_rfl hg) ?_
  rw [← two_mul]
  refine le_trans (mul_le_mul_of_nonneg_right h.two (growth_pos ..).le) ?_
  rw [growth,← exp_add,exp_le_exp,localRate]
  linarith [mul_le_mul_of_nonneg_left ht hu.le,mul_pos hu s.time]

end Head


end

end Paper
end PierceResidues
