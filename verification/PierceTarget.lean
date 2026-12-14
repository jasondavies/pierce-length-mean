module

public import PiercePacketSum

/-!
# Phase parameters under a change of conductor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

open Real

variable {B a d m g k D u v : ℕ} {T ξ β : ℝ}

def stablePhase (r : ℕ → ℕ) (D : ℕ) :=
  ∀ k, k ∣ D → (r D : ZMod k) = (r k : ZMod k) ∧ IsUnit ((r k : ZMod k) - 1)

theorem stablePhase.down {r : ℕ → ℕ} (h : stablePhase r D) (hd : k ∣ D) :
    stablePhase r k := by
  intro l hl
  obtain ⟨e,h1⟩ := h l (hl.trans hd)
  have t := congrArg (castHom hl (ZMod l)) (h k hd).1
  rw [map_natCast, map_natCast] at t
  exact ⟨t.symm.trans e,h1⟩

def fraction (u v D : ℕ) := (ratioPhase D u v).val

theorem fraction_stable (hd : 0 < D) (hv : D.Coprime v)
    (hc : D.Coprime ((u:ℤ)-v).natAbs) : stablePhase (fraction u v) D := by
  intro k hk
  have := NeZero.mk hd.ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos hk hd).ne'
  obtain ⟨hi,h2⟩ := ratio_compatible hv hc hk
  have e := congrArg (castHom hk (ZMod k)) (natCast_zmod_val (ratioPhase D u v))
  rw [map_natCast,h2] at e
  simp only [fraction,natCast_zmod_val,e,hi,and_self]

theorem zero_stable (D : ℕ) : stablePhase (fun _ => 0) D := by
  intro k _
  simp

def targets (ξ T β : ℝ) (r : ℕ → ℕ) (d : ℕ) :=
  d.divisors.filter fun D => Projector ξ T β d D ∧ stablePhase r D

variable {r : ℕ → ℕ}

theorem mem_targets (hd : 0 < d) :
    D ∈ targets ξ T β r d ↔ Projector ξ T β d D ∧ stablePhase r D :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1.dvd,hd.ne'⟩,h⟩⟩

theorem targets_count (h : Scale ξ T) (hd : 0 < d) (hl : log d ≤ T^50) (β : ℝ) (r : ℕ → ℕ) :
    ((targets ξ T β r d).card:ℝ) ≤ growth T (54*ξ) := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (h.primes _ hd hl)
  intro D hD
  exact mem_filter.mpr ⟨(mem_filter.mp hD).1,(mem_filter.mp hD).2.1.use⟩

def phaseIndex (r : ℕ → ℕ) (k a : ℕ) : ZMod k := (1 - (r k : ZMod k)) * (a:ZMod k)⁻¹

theorem phase_index_mul (r : ℕ → ℕ) (hc : a.Coprime k) :
    phaseIndex r k a * (a:ZMod k) = 1 - (r k:ZMod k) := by
  rw [phaseIndex, mul_assoc, mul_comm _ (a:ZMod k),
    mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hc), mul_one]

theorem phase_index_mod {b : ℕ} (hr : stablePhase r k) (ha : a.Coprime k) (hb : b.Coprime k)
    (h : phaseIndex r k a = phaseIndex r k b) : a ≡ b [MOD k] := by
  have ht : IsUnit (phaseIndex r k a) :=
    isUnit_of_mul_isUnit_left (show IsUnit (phaseIndex r k a * (a:ZMod k)) by
      rw [phase_index_mul r ha, ← neg_sub]
      exact (hr k (dvd_refl k)).2.neg)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  apply ht.mul_left_cancel
  rw [phase_index_mul r ha, h, phase_index_mul r hb]

theorem kick_slice (hd : 0 < d) (hp : Projector ξ T β d D) (hr : stablePhase r D)
    (a : ℕ) (f : Row (source a d)) :
    let b := D.gcd (a.gcd d)
    let k := D/b
    a.Coprime k ∧ k ∣ source a d ∧
    powerRow (sliceRow D (r D) (kick a d f)) ≤
      (a.gcd d:ℝ) / b.totient ^ 2 * powerRow (sliceRow k (phaseIndex r k a).val f) := by
  let b := D.gcd (a.gcd d)
  let k := D/b
  have h1 : b ∣ D := Nat.gcd_dvd_left ..
  have h2 := Nat.div_dvd_of_dvd h1
  have hg := Nat.gcd_pos_of_pos_right a hd
  have := NeZero.mk hd.ne'
  have := NeZero.mk (source_pos a hd).ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos h1 hp.pos).ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos h2 hp.pos).ne'
  have := NeZero.mk hg.ne'
  have hc := Fourier.split_dvd (source_mul a d).symm hp.dvd hp.sf (a := b) rfl (b := k) rfl
  have hk := hc.2.2.2
  have ha : a.Coprime k := by
    have h := hc.2.2.1.mul_left ((red_unit a hd).of_dvd_right hk)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)] at h
  have e : phaseIndex r k a * (a:ZMod k) = 1 - (r D:ZMod k) := by
    rw [(hr k h2).1, phase_index_mul r ha]
  have hu : IsUnit ((r D : ZMod b)-1) := by rw [(hr b h1).1]; exact (hr b h1).2
  refine ⟨ha,hk,?_⟩
  have eq : turn a hd = Fourier.digitUnit a rfl (source_mul a d).symm := by
    apply Units.ext
    simp only [turn, Units.val_neg, coe_unitOfCoprime, Fourier.digitUnit, IsUnit.unit_spec]
  change powerRow (sliceRow D (r D) (kick a d f)) ≤ (a.gcd d:ℝ) / b.totient ^ 2 *
    powerRow (sliceRow k (phaseIndex r k a).val f)
  rw [sliceRow_eq hk, sliceRow_eq hp.dvd, kick_twisted, eq]
  simp only [powerRow, unitsAt_all]
  exact Fourier.digit_projection a rfl (source_dvd a d) (source_mul a d).symm
    hp.dvd hp.sf rfl rfl (r D) hu (phaseIndex r k a) e f


theorem slice_contract (hd : 0 < d) (hp : D ∣ d) (r : ℕ) (f : Row d) :
    powerRow (sliceRow D r f) ≤ powerRow f := by
  have := NeZero.mk hd.ne'
  rw [sliceRow_eq hp]
  simp only [powerRow, unitsAt_all]
  exact Fourier.projection_contract ..

theorem phase_price (h : Scale ξ T) (P : Packet ξ T) (hp : Projector ξ T β m D)
    (hb : β ≤ 0.70) (hr : stablePhase r D) (hm : 0 < m) (f : Row m) :
    ∑ a ∈ P.digits with a.Coprime D,
      P.w a * powerRow (sliceRow D (phaseIndex r D a).val f) ≤
        growth T (-β + 5*gamma ξ) * powerRow f := by
  have := NeZero.mk hp.pos.ne'
  have := NeZero.mk hm.ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hp.dvd) hm).ne'
  let S := P.digits.filter fun a => a.Coprime D
  have sub : S ⊆ P.digits := filter_subset ..
  have cost : ∀ t : ZMod D, ∑ a ∈ S with phaseIndex r D a = t, P.w a ≤
      growth T (-β + 4*gamma ξ) := by
    intro t
    let U := S.filter fun a => phaseIndex r D a = t
    have sub' : U ⊆ S := filter_subset ..
    have cmp : ∀ a ∈ U, ∀ b ∈ U, a ≡ b [MOD D] := by
      intro a ha b hb
      exact phase_index_mod hr (mem_filter.mp (sub' ha)).2 (mem_filter.mp (sub' hb)).2
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    refine (P.sum_mod hp.pos (sub'.trans sub) cmp).trans ?_
    have hl : growth T β ≤ D := (growth_lower hp.pos).mpr hp.low
    have hy : growth T β ≤ P.Y := (growth_lower P.pos).mpr
      ((mul_le_mul_of_nonneg_right (by linarith : β ≤ 0.9) h.time.le).trans P.size)
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_left zero_le_one (growth_pos ..) hy)
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (growth_pos ..) hl)) (growth_pos ..).le) ?_
    rw [← add_div, div_eq_mul_inv, growth_inv, mul_assoc, growth_mul]
    have h3 : 1 + 2 ≤ growth T (gamma ξ) := by linarith [h.large,h.cheap]
    refine le_trans (mul_le_mul_of_nonneg_right h3 (growth_pos ..).le) (le_of_eq ?_)
    rw [growth_mul]
    congr 1
    ring
  have hf : ∑ t : ZMod D, powerRow (sliceRow D t.val f) ≤
      growth T (gamma ξ) * powerRow f := by
    simp only [powerRow, sliceRow_eq hp.dvd, unitsAt_all]
    have e := (Nat.mul_div_cancel' hp.dvd).symm
    have he := Fourier.kernel_size (Nat.div_dvd_of_dvd hp.dvd) e
    have h1 := (hp.top.trans (show T ≤ T^50 by linarith [h.big,h.time]))
    rw [Fourier.unit_frame _ e]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)) (Nat.cast_le.mpr he)).trans
          (h.phi D hp.pos h1)) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hf (growth_pos T (-β + 4*gamma ξ)).le).trans
    (le_of_eq (by rw [← mul_assoc, growth_mul, show -β + 4*gamma ξ + gamma ξ =
      -β + 5*gamma ξ by ring])))
  rw [← sum_fiberwise S (phaseIndex r D), mul_sum]
  refine sum_le_sum fun t _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost t) (powerRow_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun a ha => by rw [(mem_filter.mp ha).2]

end

end Paper
end PierceResidues
