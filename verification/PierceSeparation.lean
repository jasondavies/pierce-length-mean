module

public import PierceRegular
public import PierceProjection

/-!
# Choosing a large squarefree projection for a pair of different last digits
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {a b d g h j u v k n m l D : ℕ} {T ξ β : ℝ}

/-- Use an upper bound on the quotient a/g. This leaves room for the
rounding of bin endpoints. -/
structure Last (ξ T : ℝ) (a d : ℕ) : Prop where
  pos : 0 < a
  top : log a ≤ T
  test : regular ξ T a
  short : log (↑(a/a.gcd d):ℝ) ≤ 0.001*T

def shiftGcd (a b d : ℕ) := (a.gcd d).gcd (b.gcd d)

structure ReducedPair (a b d j g h n u v : ℕ) : Prop where
  jp : 0 < j
  ga : j*g = a.gcd d
  gb : j*h = b.gcd d
  ja : j*u = a
  jb : j*v = b
  jd : j*n = d
  cop : g.Coprime h

theorem reduce_pair (a b : ℕ) (hd : 0 < d) :
    let j := shiftGcd a b d
    ReducedPair a b d j (a.gcd d/j) (b.gcd d/j) (d/j) (a/j) (b/j) := by
  have j1 := Nat.gcd_dvd_left (a.gcd d) (b.gcd d)
  have j2 := Nat.gcd_dvd_right (a.gcd d) (b.gcd d)
  have jp := Nat.gcd_pos_of_pos_left (b.gcd d) (Nat.gcd_pos_of_pos_right a hd)
  exact ⟨jp, Nat.mul_div_cancel' j1, Nat.mul_div_cancel' j2,
    Nat.mul_div_cancel' (j1.trans (Nat.gcd_dvd_left ..)),
    Nat.mul_div_cancel' (j2.trans (Nat.gcd_dvd_left ..)),
    Nat.mul_div_cancel' (j1.trans (Nat.gcd_dvd_right ..)), Nat.coprime_div_gcd_div_gcd jp⟩

namespace ReducedPair

theorem flip (r : ReducedPair a b d j g h n u v) : ReducedPair b a d j h g n v u :=
  ⟨r.jp,r.gb,r.ga,r.jb,r.ja,r.jd,r.cop.symm⟩

theorem left (r : ReducedPair a b d j g h n u v) :
    g * source a d = n ∧ g * (a / a.gcd d) = u := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left r.jp
    rw [← mul_assoc, r.ga, source_mul, r.jd]
  · apply Nat.eq_of_mul_eq_mul_left r.jp
    rw [← mul_assoc, r.ga, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), r.ja]

theorem short (r : ReducedPair a b d j g h n u v) (ha : Last ξ T a d)
    (hg : log g < 0.025*T) : log u ≤ 0.026*T := by
  have hp := Nat.pos_of_mul_pos_left (show 0 < j*u by rw [r.ja]; exact ha.pos)
  have h := (r.left.2.symm ▸ hp : 0 < g * (a/a.gcd d))
  have hg' := Nat.pos_of_mul_pos_right h
  have hb := Nat.pos_of_mul_pos_left h
  rw [← r.left.2, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  linarith [ha.short]

end ReducedPair

structure Projector (ξ T β : ℝ) (m D : ℕ) : Prop where
  dvd : D ∣ m
  sf : Squarefree D
  use : eligible ξ T D
  low : β*T ≤ log D
  top : log D ≤ T

theorem Projector.pos (h : Projector ξ T β m D) : 0 < D :=
  Nat.pos_of_ne_zero h.sf.ne_zero

theorem log_dvd (hb : 0 < b) (hd : a ∣ b) : log a ≤ log b :=
  log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hd hb)
    (by exact_mod_cast Nat.le_of_dvd hb hd)

theorem wide_projection (ht : 0 ≤ T) (ha : Last ξ T a d) (r : ReducedPair a b d j g h n u v)
    (hg : 0.025*T ≤ log g) :
    ∃ D, D ∣ g ∧ D.Coprime h ∧ Projector ξ T 0.02 (source b d) D := by
  have hga : g ∣ a := (dvd_of_mul_left_dvd (show j*g ∣ a from r.ga.symm ▸
    Nat.gcd_dvd_left a d))
  have gp := Nat.pos_of_dvd_of_pos hga ha.pos
  obtain ⟨D,hd,hs,he,_,hl⟩ := squarefree_choice gp (regular_dvd ha.pos ha.test hga) Nat.one_pos
  have hc := r.cop.of_dvd_left hd
  have hb : D ∣ source b d := hc.dvd_of_dvd_mul_left (by rw [r.flip.left.1, ← r.left.1]
                                                         exact dvd_mul_of_dvd_left hd _)
  rw [Nat.cast_one,log_one] at hl
  exact ⟨D,hd,hc,hb,hs,he,by linarith,(log_dvd ha.pos (hd.trans hga)).trans ha.top⟩

theorem gap_cost (hp : 0 < u) (hq : 0 < v) (hu : log u ≤ 0.026*T)
    (hv : log v ≤ 0.026*T) (he : u ≠ v) :
    0 < u*v*((u:ℤ)-v).natAbs ∧ log (↑(u*v*((u:ℤ)-v).natAbs):ℝ) ≤ 0.078*T := by
  have hg : 0 < ((u:ℤ)-v).natAbs := by omega
  have h : log (↑((u:ℤ)-v).natAbs:ℝ) ≤ 0.026*T := by
    rcases le_total u v with h | h
    · exact (log_le_log (by positivity)
        (by exact_mod_cast (by omega : ((u:ℤ)-v).natAbs ≤ v))).trans hv
    · exact (log_le_log (by positivity)
        (by exact_mod_cast (by omega : ((u:ℤ)-v).natAbs ≤ u))).trans hu
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_mul,
    log_mul (by positivity) (by positivity)]
  linarith

theorem close_projection (ht : 0 ≤ T) (hp : 0 < u) (hq : 0 < v) (he : u ≠ v)
    (hu : log u ≤ 0.026*T) (hv : log v ≤ 0.026*T) (r : ReducedPair a b d j g h n u v)
    (hk : 0 < k) (hl : k ∣ source a d) (hc : regular ξ T k)
    (h1 : 0.899*T ≤ log k) (h2 : log k ≤ T) :
    ∃ D, D ∣ k ∧ D.Coprime h ∧ D.Coprime v ∧ D.Coprime ((u:ℤ)-v).natAbs ∧
      Projector ξ T 0.70 (source b d) D := by
  obtain ⟨h0,h3⟩ := gap_cost hp hq hu hv he
  obtain ⟨D,hd,hs,hel,cp,h4⟩ := squarefree_choice hk hc h0
  obtain ⟨c1,c2⟩ := Nat.coprime_mul_iff_right.mp cp
  have cv := (Nat.coprime_mul_iff_right.mp c1).2
  have ch := cv.of_dvd_right (dvd_of_mul_right_dvd (dvd_of_eq r.flip.left.2))
  have hm : D ∣ source b d := by
    apply ch.dvd_of_dvd_mul_left
    rw [r.flip.left.1, ← r.left.1]
    exact dvd_mul_of_dvd_right (hd.trans hl) _
  exact ⟨D,hd,ch,cv,c2,hm,hs,hel,by linarith,(log_dvd hk hd).trans h2⟩


def ratioPhase (D u v : ℕ) : ZMod D := (u:ZMod D) * (v:ZMod D)⁻¹

theorem ratio_mul (hv : D.Coprime v) :
    ratioPhase D u v * (v:ZMod D) = (u:ZMod D) := by
  rw [ratioPhase, mul_assoc, mul_comm _ (v:ZMod D),
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hv.symm), mul_one]

theorem ratio_unit [NeZero D] (hv : D.Coprime v) (hc : D.Coprime ((u:ℤ)-v).natAbs) :
    IsUnit (ratioPhase D u v - 1) := by
  have h := (ZMod.isUnit_iff_coprime ..).mpr hc.symm
  have h' : IsUnit (((((u:ℤ)-v).natAbs:ℕ):ℤ):ZMod D) := by rw [Int.cast_natCast]; exact h
  rw [Int.natCast_natAbs] at h'
  rcases le_total (0:ℤ) (u-v) with h1 | h1
  · rw [abs_of_nonneg h1, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h'
    exact (Fourier.distinct_change _ _ _ (ratio_mul hv) h').2
  · rw [abs_of_nonpos h1, Int.cast_neg, IsUnit.neg_iff,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h'
    exact (Fourier.distinct_change _ _ _ (ratio_mul hv) h').2

theorem ratio_compatible [NeZero k] (hv : D.Coprime v) (hc : D.Coprime ((u:ℤ)-v).natAbs)
    (hD : k ∣ D) :
    IsUnit ((ratioPhase k u v) - 1) ∧
      ZMod.castHom hD (ZMod k) (ratioPhase D u v) = ratioPhase k u v := by
  have h := hv.of_dvd_left hD
  have he := congrArg (ZMod.castHom hD (ZMod k)) (ratio_mul (u := u) hv)
  rw [map_mul, map_natCast, map_natCast] at he
  exact ⟨ratio_unit h (hc.of_dvd_left hD),
    ((ZMod.isUnit_iff_coprime ..).mpr h.symm).mul_right_cancel
      (he.trans (ratio_mul h).symm)⟩

end

end Paper
end PierceResidues
