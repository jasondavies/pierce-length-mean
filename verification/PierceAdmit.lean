module

public import PierceShare

/-!
# The simultaneous denominator and conductor conditions
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N n q h g m d k a B X : ℕ} {T ξ : ℝ}

def links (n h d g : ℕ) : Prop :=
  d.Coprime (n/h) ∧ (d/g).Coprime n

def route (n h d g a : ℕ) : Prop :=
  a.gcd d = g ∧ n.gcd a = h ∧ permitted n a d

theorem route_links (ha : route n h d g a) : links n h d g := by
  obtain ⟨rfl,rfl,_,hs,hd⟩ := ha
  exact ⟨hd,hs⟩

theorem route_multiple (ha : route n h d g a) : h*g ∣ a := by
  obtain ⟨rfl,rfl,hg,_⟩ := ha
  refine (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right n a)).mp ?_
  rw [hg]
  exact Nat.gcd_dvd_left ..

theorem route_tests (hn : 0 < n) (hd : 0 < d) (ha : route n h d g a) :
    (a/(h*g)).Coprime (n/h) ∧ (a/(h*g)).Coprime (d/g) := by
  obtain ⟨rfl,rfl,he,_⟩ := ha
  have hi : a.gcd d ∣ period n a := he.dvd.trans (Nat.gcd_dvd_left ..)
  rw [← Nat.div_div_eq_div_mul]
  exact ⟨(den_period hn a).symm.of_dvd_left (Nat.div_dvd_of_dvd hi),
    by
      change (period n a / a.gcd d).Coprime (d/a.gcd d)
      rw [he]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)⟩

theorem route_of_tests (hn : 0 < n) (hh : h ∣ n) (hg : g ∣ d)
    (hl : links n h d g) (ha : h*g ∣ a)
    (hk : (a/(h*g)).Coprime (n/h)) (hm : (a/(h*g)).Coprime (d/g)) :
    route n h d g a := by
  let k := a/(h*g)
  let q := n/h
  let m := d/g
  have hkq : k.Coprime q := hk
  have hkm : k.Coprime m := hm
  have hmq : m.Coprime n := hl.2
  have h1 : g.Coprime q := hl.1.of_dvd_left hg
  have h2 : h.Coprime m := hmq.symm.of_dvd_left hh
  have hj : a = h*g*k := (Nat.mul_div_cancel' ha).symm
  have hnq : n = h*q := (Nat.mul_div_cancel' hh).symm
  have hdm : d = g*m := (Nat.mul_div_cancel' hg).symm
  have e1 : n.gcd a = h := by
    rw [hj,hnq,mul_assoc,Nat.gcd_mul_left,(h1.mul_left hkq).symm.gcd_eq_one,mul_one]
  have e2 : a.gcd d = g := by
    rw [hj, hdm,mul_comm h g,mul_assoc,Nat.gcd_mul_left,(h2.mul_left hkm).gcd_eq_one,mul_one]
  have e3 : (period n a).gcd d = g := by
    rw [period,e1,hj,mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hh hn),
      hdm,Nat.gcd_mul_left,hkm.gcd_eq_one,mul_one]
  exact ⟨e2,e1,e2.trans e3.symm,by rw [source,e2]; exact hl.2,
    by rw [denominator,e1]; exact hl.1⟩

def slotFactor (ω : Weight N) (n h d a : ℕ) : ℂ :=
  if n.gcd a = h then ω a * multiplier n a d else 0

theorem slotFactor_norm (ω : Weight N) (n h d : ℕ) (ha : 0 < a) :
    ‖slotFactor ω n h d a‖ ≤ 1 := by
  rw [slotFactor]
  split
  · rw [norm_mul,ω.unit _ ha,one_mul]
    exact multiplier_le ..
  · simp

theorem slotFactor_zero (ω : Weight N) (hg : a.gcd d = g) (hz : ¬route n h d g a) :
    slotFactor ω n h d a = 0 := by
  simp only [slotFactor,multiplier]
  split
  · next hh => rw [ite_eq_right (fun hp => hz ⟨hg,hh,hp⟩),mul_zero]
  · rfl

theorem slotFactor_eq (ω : Weight N) (ha : route n h d g a) : slotFactor ω n h d a = ω a := by
  rw [slotFactor,ite_eq_left ha.2.1, multiplier,ite_eq_left ha.2.2,mul_one]

end

end Paper
end PierceResidues
