module

public import PierceIdeal

/-!
# Orthogonal restrictions of conductor rows
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {a d B A n Q m : ℕ} {T : ℝ} {f g : Space B}

def restrictMap (B : ℕ) (p : ℕ → Prop) : Space B →ₗ[ℂ] Space B where
  toFun f := vector B fun i => if p i.1 then row f i.1 i.2 else 0
  map_add' f g := by
    apply space_ext
    intro d hd hb x
    simp only [row_vector _ hd hb,row_add]
    split <;> simp
  map_smul' z f := by
    apply space_ext
    intro d hd hb x
    simp only [RingHom.id_apply,row_vector _ hd hb,row_smul]
    split <;> simp

theorem row_restrict (p : ℕ → Prop) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (restrictMap B p f) d = if p d then row f d else 0 := by
  funext x
  simp only [restrictMap,LinearMap.coe_mk,AddHom.coe_mk,row_vector _ hd hb]
  split <;> rfl

theorem norm_restrict (p : ℕ → Prop) (f : Space B) : ‖restrictMap B p f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← power_total,← power_total f]
  refine sum_le_sum fun d hd => ?_
  rw [row_restrict p f (mem_Icc.mp hd).1 (mem_Icc.mp hd).2]
  split
  · exact le_rfl
  · rw [powerRow_zero]; exact powerRow_nonneg _

theorem restrict_complement (p : ℕ → Prop) (f : Space B) :
    restrictMap B p f + restrictMap B (fun d => ¬p d) f = f := by
  apply space_ext
  intro d hd hb x
  rw [row_add,row_restrict _ _ hd hb,row_restrict _ _ hd hb]
  by_cases h : p d <;> simp [h]

def bottom (B : ℕ) (T : ℝ) := restrictMap B fun d => ¬high T d
def upper (B : ℕ) (T : ℝ) := restrictMap B (high T)

theorem row_bottom (T : ℝ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (bottom B T f) d = if high T d then 0 else row f d := by
  rw [bottom,row_restrict _ _ hd hb]
  simp

theorem bottom_split (T : ℝ) (f : Space B) : upper B T f + bottom B T f = f :=
  restrict_complement _ _

theorem bottom_norm (T : ℝ) (f : Space B) : ‖bottom B T f‖ ≤ ‖f‖ :=
  norm_restrict _ _

theorem bottom_fixed (T : ℝ) (f : Space B) :
    bottom B T (bottom B T f) = bottom B T f := by
  apply space_ext
  intro d hd hb x
  simp only [row_bottom _ _ hd hb]
  split <;> rfl

theorem row_out (f : Space B) (hd : ¬d ∈ Icc 1 B) : row f d = 0 := by
  funext x
  exact dite_eq_right (by
    intro h
    exact hd (mem_Icc.mpr ⟨(mem_region.mp h).1,(mem_region.mp h).2⟩))

theorem row_iff (f : Space B) (d : ℕ) :
    row f d ≠ 0 → 0 < d ∧ d ≤ B := by
  intro he
  by_contra ht
  exact he (row_out f (fun h => ht (mem_Icc.mp h)))

def bounded (T : ℝ) (f : Space B) := ∀ d, row f d ≠ 0 → log d ≤ T

theorem bottom_bounded (T : ℝ) (f : Space B) : bounded (0.05*T) (bottom B T f) := by
  intro d he
  obtain ⟨hd,hb⟩ := row_iff _ _ he
  rw [row_bottom _ _ hd hb] at he
  by_contra! h
  exact he (ite_eq_left (show high T d from h))

def noMass (f : Space B) : Prop := row f 1 = 0

theorem noMass.restrict (hf : noMass f) (p : ℕ → Prop) : noMass (restrictMap B p f) := by
  unfold noMass at *
  by_cases hb : 1 ≤ B
  · rw [row_restrict _ _ one_pos hb,hf,ite_self]
  · exact row_out _ fun h => hb (mem_Icc.mp h).2

theorem noMass.smul (hf : noMass f) (z : ℂ) : noMass (z • f) := by
  funext x
  unfold noMass at hf
  simp only [row_smul,hf,Pi.zero_apply,mul_zero]

theorem noMass.sub (hf : noMass f) (hg : noMass g) : noMass (f-g) := by
  funext x
  unfold noMass at *
  rw [row_sub,hf,hg,sub_self,Pi.zero_apply]

theorem noMass_sum {ι : Type*} (s : Finset ι) {f : ι → Space B}
    (hf : ∀ i ∈ s, noMass (f i)) : noMass (∑ i ∈ s, f i) := by
  funext x
  rw [row_sum]
  exact sum_eq_zero fun i hi => congrFun (hf i hi) x

end

end Paper
end PierceResidues
