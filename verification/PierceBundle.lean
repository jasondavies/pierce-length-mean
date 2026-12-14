module

public import PiercePointRun

/-!
# Linear action of a word on all removed divisors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

abbrev Bundle (n B : ℕ) := Div n → Space B

def pin (r : Div n) (f : Space B) : Bundle n B := fun t => if r = t then f else 0

def rootDiv (hn : 0 < n) : Div n := ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

def initialState (hn : 0 < n) (B : ℕ) := pin (rootDiv hn) (uniform B)

def landed (r : Div n) (u : Finset ℕ) := newIndex (product u) r

theorem landed_val (r : Div n) (u : Finset ℕ) :
    (landed r u).val = r.val * gain (residual r) u := rfl

theorem landed_den (r : Div n) (u : Finset ℕ) :
    residual (landed r u) = after (residual r) u := (Nat.div_div_eq_div_mul ..).symm

theorem landed_union (r : Div n) (h : Disjoint u v) :
    landed r (u ∪ v) = landed (landed r u) v := by
  apply Subtype.ext
  rw [landed_val,landed_val,landed_val,gain_join (residual_pos r) h,landed_den,mul_assoc]

theorem landed_empty (r : Div n) : landed r ∅ = r := by
  apply Subtype.ext
  simp [landed_val,gain,product]

theorem landed_start (hn : 0 < n) (u : Finset ℕ) :
    (landed (rootDiv hn) u).val = gain n u := by
  rw [landed_val]
  simp [rootDiv,residual]

theorem pin_decomp (f : Bundle n B) : ∑ r, pin r (f r) = f := by
  funext t
  simp [Finset.sum_apply,pin]

theorem pin_smul (r : Div n) (z : ℂ) (f : Space B) : pin r (z • f) = z • pin r f := by
  funext t
  simp [pin,smul_ite]

theorem pin_sub (r : Div n) (f g : Space B) : pin r (f-g) = pin r f - pin r g := by
  funext t
  by_cases h : r = t <;> simp [pin,h]

theorem volume_pin (r : Div n) (f : Space B) : volume (pin r f) = ‖f‖ := by
  unfold volume pin
  simp [apply_ite norm]

theorem volume_sum (s : Finset ι) (F : ι → Bundle n B) :
    volume (∑ i ∈ s, F i) ≤ ∑ i ∈ s, volume (F i) := by
  simp only [volume,Finset.sum_apply]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => norm_sum_le ..

theorem volume_smul (z : ℂ) (f : Bundle n B) : volume (z • f) = ‖z‖ * volume f := by
  simp only [volume,Pi.smul_apply,norm_smul,mul_sum]

def ship (n B : ℕ) (u : Finset ℕ) (P : ℕ → Prop) : Bundle n B →ₗ[ℂ] Bundle n B where
  toFun f := ∑ r : Div n, if P (residual r) then
    pin (landed r u) (wordMap B (residual r) u (f r)) else 0
  map_add' f g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · funext t
      simp [pin,ite_add_ite]
    · rw [add_zero]
  map_smul' z f := by
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,pin_smul,smul_sum,smul_ite,smul_zero]

theorem ship_pin (u : Finset ℕ) (P : ℕ → Prop) (r : Div n) (f : Space B) :
    ship n B u P (pin r f) = if P (residual r) then
      pin (landed r u) (wordMap B (residual r) u f) else 0 := by
  rw [ship,LinearMap.coe_mk,AddHom.coe_mk,sum_eq_single_of_mem r (mem_univ _)]
  · rw [show pin r f r = f by simp [pin]]
  · intro i _ hi
    rw [show pin r f i = 0 by simp [pin,Ne.symm hi],map_zero]
    simp [show pin (landed i u) (0:Space B) = 0 by funext; simp [pin]]

theorem ship_join (hu : u ∈ words A Y) (hv : v ∈ words Y C)
    (P Q : ℕ → Prop) (f : Bundle n B) :
    ship n B v Q (ship n B u P f) =
    ship n B (u ∪ v) (fun m => P m ∧ Q (after m u)) f := by
  rw [← pin_decomp f,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [ship_pin,ship_pin (u ∪ v)]
  by_cases h : P (residual r)
  · simp only [ite_true,ship_pin,landed_den,landed_union _ (adjacent_disjoint hu hv),
      wordMap_union (residual_pos r) hu hv,h,true_and]
  simp [h]


end

end Paper
end PierceResidues
