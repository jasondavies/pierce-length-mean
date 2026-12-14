module

public import PierceSpectral

/-!
# Rescaling one bin at a prescribed gcd
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

open PierceResidues.Fourier

variable {ξ T : ℝ} {a d g l m j B : ℕ} {c : ℕ → ℕ → ℂ}

namespace Packet
variable (P : Packet ξ T)

theorem gcd_left (ha : a ∈ P.byGcd d g) : g ∣ a := by
  rw [← (mem_filter.mp ha).2]
  exact Nat.gcd_dvd_left ..

theorem gcd_coprime (hd : 0 < d) (ha : a ∈ P.byGcd d g) :
    Nat.Coprime (a / g) (d / g) := by
  rw [← (mem_filter.mp ha).2]
  exact red_unit a hd

theorem reduced_pos (ha : a ∈ P.byGcd d g) : 0 < a/g :=
  Nat.div_pos (Nat.le_of_dvd (P.positive (mem_filter.mp ha).1) (P.gcd_left ha))
    (Nat.pos_of_dvd_of_pos (P.gcd_left ha) (P.positive (mem_filter.mp ha).1))

def width (T : ℝ) (g : ℕ) := min (2*P.Y/g) (2^maxBits T)

theorem width_bound (h : Scale ξ T) (ha : a ∈ P.byGcd d g) :
    a/g ≤ P.width T g := by
  have ha' := (mem_filter.mp ha).1
  exact le_min (Nat.div_le_div_right (P.support _ ha').2.1) (maxBits_room h
    ((log_dvd (P.positive ha') (Nat.div_dvd_of_dvd (P.gcd_left ha))).trans
      (by linarith [P.top ha',h.time])))

theorem width_large (h : Scale ξ T) (ha : a ∈ P.byGcd d g) (hl : 0.0001*T ≤ log (↑(a/g):ℝ)) :
    0 < P.width T g ∧ 0.0001*T ≤ log (P.width T g) := by
  have hp := P.reduced_pos ha
  have he := P.width_bound h ha
  exact ⟨hp.trans_le he,hl.trans (log_le_log (by positivity) (Nat.cast_le.mpr he))⟩

def alpha (h : Scale ξ T) (hd : 0 < d) (g : ℕ) (hc : P.fits c) :
    Alphabet (d/g) ↥(P.byGcd d g) where
  v a := a.val/g
  c a := (g:ℂ)*c a d
  hv a := P.gcd_coprime hd a.property
  hin := by
    intro a b he
    exact Subtype.ext ((Nat.mul_div_cancel' (P.gcd_left a.property)).symm.trans
      ((congrArg (g*·) he).trans (Nat.mul_div_cancel' (P.gcd_left b.property))))
  hpos a := P.reduced_pos a.property
  Z := P.width T g
  K := maxBits T
  P := primeCut T
  A := copyLimit ξ T
  W := (g:ℝ) * (growth T (3*gamma ξ) / P.Y)
  hz a := P.width_bound h a.property
  hc a := by
    rw [norm_mul, Complex.norm_natCast]
    have ha := (mem_filter.mp a.property).1
    exact mul_le_mul_of_nonneg_left ((hc _ ha d).trans (P.weight _ ha).2) (by positivity)
  hk := min_le_right ..
  ha a := by
    have ha := (mem_filter.mp a.property).1
    exact sum_copies (eligible_dvd (P.positive ha) (P.test ha).1
      (Nat.div_dvd_of_dvd (P.gcd_left a.property))) _

theorem economy (h : Scale ξ T) (hd : 0 < d) (g : ℕ) (hc : P.fits c) :
    Economical ξ T (P.alpha h hd g hc) := by
  have hy := P.pos
  have hp := growth_pos T (3*gamma ξ)
  refine ⟨rfl,rfl,rfl,?_,by simp only [alpha]; positivity,?_⟩
  · change (g:ℝ) * (growth T (3*gamma ξ) / P.Y) * (P.width T g:ℝ) ≤ _
    have hb : (g:ℝ) * P.width T g ≤ 2 * P.Y := by
      have he := Nat.mul_le_mul_left g (show P.width T g ≤ 2*P.Y/g from min_le_left ..)
      exact_mod_cast he.trans (Nat.mul_div_le (2*P.Y) g)
    calc
      _ = (g * (P.width T g:ℝ)) * (growth T (3*gamma ξ) / P.Y) := by ring
      _ ≤ (2 * (P.Y:ℝ)) * (growth T (3*gamma ξ) / P.Y) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 2 * growth T (3*gamma ξ) := by field_simp
      _ ≤ _ := by
        have hh : 2 ≤ growth T (gamma ξ) := by linarith [h.large,h.cheap]
        refine (mul_le_mul_of_nonneg_right hh hp.le).trans ?_
        rw [growth_mul, show gamma ξ + 3*gamma ξ = 4*gamma ξ by ring]
  · refine le_trans ?_ (P.gcd_weight h hd g)
    rw [sum_mul, ← sum_coe_sort]
    refine sum_le_sum fun a _ => ?_
    simp only [alpha,norm_mul,Complex.norm_natCast]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hc _ (mem_filter.mp a.property).1 _) (by positivity)

end Packet

end

end Paper
end PierceResidues
