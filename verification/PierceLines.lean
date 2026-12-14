module

public import PierceAbel

/-!
# Progressions indexed by units and the total contribution of multiples
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {Y R D m a t : ℕ}

def unitLine (D : ℕ) (v : (ZMod m)ˣ) (a : ℕ) :=
  D ∣ a ∧ ((a / D : ℕ) : ZMod m) = v

theorem unitLine.coprime {v : (ZMod m)ˣ} (ha : unitLine D v a) : (a/D).Coprime m :=
  (ZMod.isUnit_iff_coprime _ _).mp (ha.2.symm ▸ v.isUnit)

theorem unitLine_mul (v : (ZMod m)ˣ) (hc : t.Coprime m) :
    unitLine D v a ∧ t ∣ a/D ↔ unitLine (D*t) ((unitOfCoprime t hc)⁻¹ * v) a := by
  have he : D ∣ a ∧ t ∣ a/D ↔ D*t ∣ a :=
    ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.1).mp h.2,fun h =>
      ⟨(dvd_mul_right ..).trans h,(Nat.dvd_div_iff_mul_dvd ((dvd_mul_right ..).trans h)).mpr h⟩⟩
  rw [unitLine,unitLine,and_right_comm,he]
  refine and_congr_right fun h => ?_
  have ht := (he.mpr h).2
  rw [← Nat.div_div_eq_div_mul]
  have hh : ((a / D:ℕ) : ZMod m) = (unitOfCoprime t hc : ZMod m) *
      ((a / D / t : ℕ) : ZMod m) := by
    rw [coe_unitOfCoprime,← Nat.cast_mul, Nat.mul_div_cancel' ht]
  rw [hh,Units.val_mul]
  constructor
  · intro hi
    rw [← hi,← mul_assoc, Units.inv_mul,one_mul]
  · intro hi
    rw [hi,← mul_assoc,Units.mul_inv,one_mul]

def classMass (Y R D t : ℕ) (v : (ZMod m)ˣ) : ℝ :=
  ∑ a ∈ Ico Y R with unitLine D v a ∧ t ∣ a/D, 1/(a:ℝ)

theorem classMass_nonneg (Y R D t : ℕ) (v : (ZMod m)ˣ) :
    0 ≤ classMass Y R D t v := sum_nonneg fun _ _ => by positivity

theorem unitLine_abel [NeZero m] (hd : 0 < D) (hy : 1 ≤ Y) (hr : Y ≤ R)
    (ht : 0 < t) (hc : t.Coprime m) (v : (ZMod m)ˣ) :
    |classMass Y R D t v - binMass Y R / ((D:ℝ)*t*m)| ≤ 2/Y := by
  let u := (unitOfCoprime t hc)⁻¹ * v
  have he : (fun a => unitLine D v a ∧ t ∣ a/D) = line (D*t) m (u:ZMod m).val := by
    funext a
    apply propext
    rw [unitLine_mul v hc, unitLine,line,← ZMod.natCast_eq_natCast_iff, natCast_zmod_val]
  simpa only [classMass,he,Nat.cast_mul] using
    line_abel (Nat.mul_pos hd ht) (NeZero.pos m) hy hr (u:ZMod m).val

theorem multiples_bound (hd : 0 < D) (hy : 1 ≤ Y) (hr : 1 ≤ R) :
    ∑ a ∈ Ico Y R with D ∣ a, 1/(a:ℝ) ≤ (1 + log R) / D := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic_initial hr) (Nat.cast_nonneg _))
  rw [sum_div]
  refine sum_injected (fun a => a/D) ?_ ?_ ?_ (fun _ _ => by positivity)
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨quotient_pos (hy.trans (mem_Ico.mp ha).1) h,
      (Nat.div_le_self ..).trans (mem_Ico.mp ha).2.le⟩
  · intro a ha b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (D*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  · intro a ha
    have he := (mem_filter.mp ha).2
    rw [Nat.cast_div_charZero he]
    have hp := hy.trans (mem_Ico.mp (mem_filter.mp ha).1).1
    exact le_of_eq (by field_simp)

theorem classMass_total [NeZero m] (hd : 0 < D) (hy : 1 ≤ Y) (hr : 1 ≤ R) (ht : 0 < t) :
    ∑ v : (ZMod m)ˣ, classMass Y R D t v ≤ (1 + log R) / ((D:ℝ)*t) := by
  have h := multiples_bound (Nat.mul_pos hd ht) hy hr
  rw [Nat.cast_mul] at h
  refine le_trans ?_ h
  unfold classMass
  rw [sum_sigma']
  refine sum_injected (fun p => p.2) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ => by positivity)
  · intro p hp
    obtain ⟨ha,hh,hv⟩ := mem_filter.mp (mem_sigma.mp hp).2
    exact mem_filter.mpr ⟨ha,(Nat.dvd_div_iff_mul_dvd hh.1).mp hv⟩
  · rintro ⟨v,a⟩ ha ⟨w,b⟩ hb he
    change a = b at he
    subst b
    have e : v = w := Units.ext
      ((mem_filter.mp (mem_sigma.mp ha).2).2.1.2.symm.trans
        (mem_filter.mp (mem_sigma.mp hb).2).2.1.2)
    subst w
    rfl

end

end Paper
end PierceResidues
