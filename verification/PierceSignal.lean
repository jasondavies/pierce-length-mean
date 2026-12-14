module

public import PierceReject
public import PierceRefined

/-!
# The ideal recurrence in unit coordinates
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod AddChar
open scoped Classical

noncomputable section

variable {B d m : ℕ} {f : Space B} {M : ℝ}

def root (d : ℕ) : ℂ := phase d (-1)

theorem root_power (hd : 0 < d) (x : ℕ) :
    root d ^ x = phase d (-(x:ZMod d)) := by
  have := NeZero.mk hd.ne'
  rw [root,phase_eq,← map_nsmul_eq_pow,nsmul_eq_mul,mul_neg_one,phase_eq]

theorem root_primitive (d : ℕ) (hd : 0 < d) : IsPrimitiveRoot (root d) d := by
  have := NeZero.mk hd.ne'
  have he : ∀ k, root d ^ k = 1 ↔ d ∣ k := by
    intro k
    rw [root_power hd,phase_eq,← (stdAddChar (N := d)).map_zero_eq_one,
      injective_stdAddChar.eq_iff,neg_eq_zero,natCast_eq_zero_iff]
  exact ⟨(he d).mpr dvd_rfl,fun k => (he k).mp⟩

def asNat (f : Space B) (d k : ℕ) : ℂ :=
  if h : k.Coprime d then row f d (unitOfCoprime _ h) else 0

theorem asNat_unit (hd : 0 < d) (f : Space B) (v : (ZMod d)ˣ) :
    asNat f d v.val.val = row f d v := by
  have := NeZero.mk hd.ne'
  rw [asNat,dite_eq_left (val_coe_unit_coprime _)]
  congr 1
  exact Units.ext (by rw [coe_unitOfCoprime,natCast_zmod_val])

theorem asNat_sum {E : Type*} [AddCommMonoid E] (p : ℂ → E) (hd : 0 < d) (f : Space B) :
    ∑ y ∈ unitsBelow d, p (asNat f d y) = ∑ v ∈ unitsAt d, p (row f d v) := by
  have := NeZero.mk hd.ne'
  rw [unitsAt_all]
  symm
  refine sum_bij (fun v _ => v.val.val)
    (fun v _ => mem_filter.mpr ⟨mem_range.mpr (val_lt _),val_coe_unit_coprime v⟩) ?_ ?_
    (fun v _ => by rw [asNat_unit hd])
  · intro a _ b _ h
    exact Units.ext (val_injective _ h)
  · intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    exact ⟨unitOfCoprime _ hc,mem_univ _,by rw [coe_unitOfCoprime,val_natCast_of_lt (mem_range.mp hy)]⟩

theorem signal_eq (u : ℕ → ℕ → ℂ) (f : Space B) : signal u f = amplitude u (asNat f) := by
  funext d
  rw [signal,amplitude]
  congr 1
  exact sum_congr rfl fun m hm => congrArg (u d m * ·)
    (asNat_sum id (Nat.pos_of_mem_divisors hm) f).symm

def capRow (f : Space B) (M : ℝ) := ∀ d, 0 < d → ∀ x, ‖row f d x‖ ≤ M

theorem cap_norm (f : Space B) : capRow f ‖f‖ := by
  intro d hd x
  by_cases hb : d ≤ B
  · have := NeZero.mk hd.ne'
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← power_total]
    refine le_trans ?_ (single_le_sum (fun i _ => powerRow_nonneg (row f i))
      (mem_Icc.mpr ⟨hd,hb⟩))
    rw [powerRow,unitsAt_all]
    exact single_le_sum (f := fun y => ‖row f d y‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  · rw [row_out f (fun h => hb (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
    exact norm_nonneg _

theorem capRow.as_nat (hf : capRow f M) (d : ℕ) (hd : 0 < d) :
    ∀ x ∈ unitsBelow d, ‖asNat f d x‖ ≤ M := by
  intro x hx
  rw [asNat,dite_eq_left (mem_filter.mp hx).2]
  exact hf d hd _

theorem asNat_power (f : Space B) (m : ℕ) :
    ∑ d ∈ m.divisors, ∑ y ∈ unitsBelow d, ‖asNat f d y‖^2 ≤ ‖f‖^2 := by
  rw [← power_total]
  refine le_trans (b := ∑ d ∈ m.divisors, powerRow (row f d))
    (le_of_eq (sum_congr rfl fun d hd =>
      asNat_sum (fun z => ‖z‖^2) (Nat.pos_of_mem_divisors hd) f)) ?_
  rw [← sum_filter_of_ne (p := fun d => d ∈ Icc 1 B)
    (fun d _ he => by
      by_contra h
      exact he (by rw [row_out f h,powerRow_zero]))]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ => powerRow_nonneg _)

theorem noMass.nat_zero (hf : noMass f) : asNat f 1 0 = 0 := by
  unfold noMass at hf
  simp [asNat,hf]

end

end Paper
end PierceResidues
