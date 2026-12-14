module

public import PierceAdmit

/-!
# Reindexing a digit block by the surviving unit
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N n h g d a B : ℕ} {T ξ : ℝ}

def orbit (hg : g ∣ d) (hc : h.Coprime (d/g)) (v : (ZMod (d/g))ˣ) (f : Row (d/g)) : Row d :=
  fun x => phase d (-x.val) * f ((-unitOfCoprime _ hc * v) * unitsMap (Nat.div_dvd_of_dvd hg) x)

theorem orbit_bound (hd : 0 < d) (hg : g ∣ d) (hc : h.Coprime (d/g))
    (v : (ZMod (d/g))ˣ) (f : Row (d/g)) :
    powerRow (orbit hg hc v f) ≤ (g:ℝ) * powerRow f := by
  have := NeZero.mk hd.ne'
  have := NeZero.mk (quotient_pos hd hg).ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos hg hd).ne'
  simp only [powerRow,unitsAt_all,orbit,norm_mul,phase_norm,one_mul]
  rw [Fourier.lift_norm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fourier.lift_bound (Nat.div_dvd_of_dvd hg) (Nat.mul_div_cancel' hg).symm)) (by positivity)

theorem links.cop (hl : links n h d g) (hh : h ∣ n) : h.Coprime (d/g) :=
  hl.2.symm.of_dvd_left hh

theorem kick_orbit (hd : 0 < d) (hg : g ∣ d) (hc : h.Coprime (d/g))
    (ha : a.gcd d = g) {v : (ZMod (d/g))ˣ} (hv : unitLine (h*g) v a)
    (f : Space B) : kick a d (row f (source a d)) = orbit hg hc v (row f (d/g)) := by
  subst g
  have hp := Nat.gcd_pos_of_pos_right a hd
  have he : a/a.gcd d = h * (a / (h*a.gcd d)) :=
    Nat.eq_of_mul_eq_mul_left hp (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      ← mul_assoc,mul_comm (a.gcd d) h,Nat.mul_div_cancel' hv.1])
  have eq : -(unitOfCoprime _ (red_unit a hd)) = (-unitOfCoprime _ hc * v) := by
    apply Units.ext
    rw [Units.val_neg,coe_unitOfCoprime,Units.val_mul,Units.val_neg,coe_unitOfCoprime]
    change -((a / a.gcd d:ℕ) : ZMod (d / a.gcd d)) = _
    rw [he,Nat.cast_mul,hv.2,neg_mul]
  funext x
  rw [kick_eval _ hd,preunit,eq]
  rfl

namespace Slot

variable (J : Slot ξ T)

def summand (ω : Weight N) (n h g d a : ℕ) (f : Space B) : Row d :=
  if a.gcd d = g then
    ((J.w a:ℂ) * slotFactor ω n h d a) • kick a d (row f (source a d)) else 0

def unitTerm (ω : Weight N) (n h g a : ℕ) :=
  ω (h*g) * (mask ω (n/h) (a/(h*g)) / a) / binMass J.Y J.R

theorem term_eq (ω : Weight N) (ha : 0 < a) (hn : 0 < n)
    (hd : 0 < d) (hh : h ∣ n) (hg : g ∣ d) (hl : links n h d g)
    {v : (ZMod (d/g))ˣ} (hv : unitLine (h*g) v a) (f : Space B) :
    J.summand ω n h g d a f =
      J.unitTerm ω n h g a • orbit hg (hl.cop hh) v (row f (d/g)) := by
  by_cases hk : (a/(h*g)).Coprime (n/h)
  · have hr := route_of_tests hn hh hg hl hv.1 hk hv.coprime
    rw [summand,ite_eq_left hr.1,slotFactor_eq ω hr,kick_orbit hd hg (hl.cop hh) hr.1 hv]
    congr 1
    have hw := ω.mul _ _ (Nat.pos_of_dvd_of_pos hv.1 ha) (quotient_pos ha hv.1)
    rw [Nat.mul_div_cancel' hv.1] at hw
    rw [w,unitTerm,mask,ite_eq_left hk,hw]
    push_cast
    ring
  · rw [unitTerm,mask,ite_eq_right hk,zero_div,mul_zero,zero_div,zero_smul,summand]
    split
    · next he =>
      rw [slotFactor_zero ω he (fun h => hk (route_tests hn hd h).1),mul_zero,zero_smul]
    · rfl

theorem term_exit (ω : Weight N) (hn : 0 < n) (hd : 0 < d) (f : Space B)
    (hz : ¬ ∃ v : (ZMod (d/g))ˣ, unitLine (h*g) v a) :
    J.summand ω n h g d a f = 0 := by
  rw [summand]
  split
  · next he =>
    rw [slotFactor_zero ω he, mul_zero,zero_smul]
    intro hr
    exact hz ⟨unitOfCoprime _ (route_tests hn hd hr).2,route_multiple hr,(coe_unitOfCoprime ..).symm⟩
  · rfl

end Slot

end

end Paper
end PierceResidues
