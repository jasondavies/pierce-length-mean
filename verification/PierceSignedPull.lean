module

public import PierceProjection

/-!
# The unit projection identity of Lemma 3.2 for signed phases
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

open ZMod

variable {m g l k : ℕ} [NeZero m] [NeZero l]

/-- Orthogonal projection on the units, with an arbitrary phase in Z/mZ. -/
def unitProjection (hd : D ∣ m) (r : ZMod m) (f : (ZMod m)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  (∑ t : (unitsMap (Nat.div_dvd_of_dvd hd)).ker,
    stdAddChar (r * ((t.val*x).val-x.val)) * f (t.val*x)) /
    (Nat.card (unitsMap (Nat.div_dvd_of_dvd hd)).ker : ℂ)

theorem unitProjection_eq (hd : D ∣ m) (r : ZMod m) :
    unitProjection hd r = Fourier.fiberProj (Nat.div_dvd_of_dvd hd) r.val := by
  funext f x
  simp only [unitProjection,Fourier.fiberProj,natCast_zmod_val]

theorem integer_reduce (hd : k ∣ m) (r : ℤ) :
    (↑(r:ZMod m).val : ZMod k) = r := by
  have h := congrArg (castHom hd (ZMod k)) (natCast_zmod_val (r:ZMod m))
  rwa [map_natCast,map_intCast] at h

variable [NeZero g] [NeZero a] [NeZero k]

/-- Lemma 3.2 with D₁ = a, D₂ = k. We also construct the phase on the
smaller group. Its image modulo k is (r−q)/(cg). -/
theorem signed_unit_pull (h : l ∣ m) (hm : m = g*l) (hd : D ∣ m) (sf : Squarefree D)
    (ha : a = D.gcd g) (hk : k = D/a) (r q : ℤ)
    (hr : IsUnit ((r:ZMod a)-(q:ZMod a))) (c : (ZMod l)ˣ) :
    ∃ s : ℕ, (s:ZMod k) = ((r:ZMod k) - q) * ((c.val.cast : ZMod k) * g)⁻¹ ∧
    ∃ H : (ZMod m)ˣ → ℂ, (∀ x, ‖H x‖ ≤ 1 / (a.totient : ℝ)) ∧
      (a = 1 → ∀ x, H x = 1) ∧
      ∀ (f : (ZMod l)ˣ → ℂ) (x : (ZMod m)ˣ),
        unitProjection hd r (fun t => stdAddChar (-((q:ZMod m)*t.val)) * f (c * unitsMap h t)) x =
          stdAddChar (-((q:ZMod m)*x.val)) * H x *
            unitProjection (Fourier.split_dvd hm hd sf ha hk).2.2.2 s f (c * unitsMap h x) := by
  obtain ⟨hag,hD,hg,hkl⟩ := Fourier.split_dvd hm hd sf ha hk
  have ham : a ∣ m := hag.trans (hm ▸ Nat.dvd_mul_right g l)
  have hkm := hkl.trans h
  let z : ZMod k := (c.val.cast : ZMod k) * g
  have hz : IsUnit z := by
    have hc : IsUnit (c.val.cast : ZMod k) := by
      rw [← unitsMap_val hkl]
      exact Units.isUnit _
    exact hc.mul ((ZMod.isUnit_iff_coprime ..).mpr hg)
  let s := (((r:ZMod k)-q)*z⁻¹).val
  have he : (s:ZMod k) = ((r:ZMod k)-q)*z⁻¹ := natCast_zmod_val _
  have hr' : IsUnit ((↑(r:ZMod m).val:ZMod a)-(↑(q:ZMod m).val:ZMod a)) := by
    rwa [integer_reduce ham,integer_reduce ham]
  obtain ⟨H,h1,h2,h3⟩ := Fourier.unit_pull h hm hd sf ha hk _ _ hr'
  have hv : (s:ZMod k)*(c.val.cast:ZMod k)*g =
      (↑(r:ZMod m).val:ZMod k)-(↑(q:ZMod m).val:ZMod k) := by
    rw [he,integer_reduce hkm,integer_reduce hkm,mul_assoc _ (c.val.cast:ZMod k)]
    change _ * z⁻¹ * z = _
    rw [mul_assoc,mul_comm z⁻¹,mul_inv_of_unit _ hz,mul_one]
  refine ⟨s,he,H,h1,h2,fun f x => ?_⟩
  have eq := h3 c s hv f x
  have hl : s < l := (val_lt (n := k) _).trans_le (Nat.le_of_dvd (NeZero.pos l) hkl)
  rw [unitProjection_eq,unitProjection_eq,val_natCast_of_lt hl]
  have ht : Fourier.twisted h c (q:ZMod m).val f =
      fun t => stdAddChar (-((q:ZMod m)*t.val)) * f (c * unitsMap h t) := by
    funext t
    rw [Fourier.twisted,natCast_zmod_val]
  rwa [ht,natCast_zmod_val] at eq

end

end Paper
end PierceResidues
