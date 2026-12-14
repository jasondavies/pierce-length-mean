module

public import PierceProposition

/-!
# Rational phases in Lemma 3.3
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {k : ℕ} {β : ℝ}

def rationalMode (q : ℚ) (D : ℕ) : ZMod D := (q.num:ZMod D) * (q.den : ZMod D)⁻¹
def residueIndex (q : ℚ) (D : ℕ) := (rationalMode q D).val

theorem rational_clear (q : ℚ) (h : IsUnit (q.den : ZMod D)) :
    rationalMode q D * q.den = (q.num:ZMod D) := by
  rw [rationalMode,mul_assoc,mul_comm _ (q.den:ZMod D),ZMod.mul_inv_of_unit _ h,mul_one]

theorem rational_stable (q : ℚ) (hD : 0 < D) (h : IsUnit (q.den : ZMod D))
    (hu : IsUnit (rationalMode q D-1)) : stablePhase (residueIndex q) D := by
  intro k hk
  have := NeZero.mk hD.ne'
  have := NeZero.mk (Nat.pos_of_dvd_of_pos hk hD).ne'
  let e := ZMod.castHom hk (ZMod k)
  have hv := h.map e
  rw [map_natCast] at hv
  have he : e (rationalMode q D) = rationalMode q k := by
    apply hv.mul_left_inj.mp
    have ht := congrArg e (rational_clear q h)
    rw [map_mul,map_natCast,map_intCast] at ht
    rw [ht,rational_clear q hv]
  have h1 := hu.map e
  rw [map_sub,he,map_one] at h1
  have hh := congrArg e (ZMod.natCast_zmod_val (rationalMode q D))
  rw [map_natCast,he] at hh
  simp only [residueIndex,ZMod.natCast_zmod_val,hh,h1,and_self]

def rationalTargets (ξ T β : ℝ) (q : ℚ) (d : ℕ) :=
  d.divisors.filter fun D => Projector ξ T β d D ∧ IsUnit (q.den : ZMod D) ∧
    IsUnit (rationalMode q D - 1)

def rationalEnergy (ξ T β : ℝ) (q : ℚ) (f : Space B) :=
  ∑ d ∈ Icc 1 B, ∑ D ∈ rationalTargets ξ T β q d,
    powerRow (sliceRow D (residueIndex q D) (row f d))

theorem rational_energy_le (ξ T β : ℝ) (q : ℚ) (f : Space B) :
    rationalEnergy ξ T β q f ≤
      ∑ d ∈ Icc 1 B, sliceCost ξ T β (residueIndex q) (row f d) := by
  refine sum_le_sum fun d hd => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => powerRow_nonneg _)
  intro D hD
  obtain ⟨hp,he,hu⟩ := (mem_filter.mp hD).2
  exact (mem_targets (mem_Icc.mp hd).1).mpr ⟨hp,rational_stable _ hp.pos he hu⟩

/-- Lemma 3.3. The numerator may have either sign. -/
theorem rational_projection (hξ : Tiny ξ) :
    ∀ᶠ T : ℝ in atTop, ∀ B : ℕ, log B ≤ T^50 → ∀ P : Packet ξ T,
      ∀ c, P.fits c → ∀ β : ℝ, 0.02 ≤ β → β ≤ 0.70 → ∀ q : ℚ, ∀ f : Space B,
      rationalEnergy ξ T β q (P.op B c f) ≤ exp (-β*T/3) * ‖f‖^2 := by
  filter_upwards [scale_eventually hξ] with T h B hb P c hc β hl ht q f
  rw [show -β*T/3 = -β/3*T by ring]
  exact (rational_energy_le ..).trans (P.projection h hb hl ht hc f _)

end

end Paper
end PierceResidues
