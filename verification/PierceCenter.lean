module

public import PiercePositive

/-!
# Centering preserves support and removes the constant coefficient
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Space B} {F : Bundle n B} {E : ℝ}

def resetState (f : Bundle n B) : Bundle n B := fun r => row (f r) 1 1 • uniform B
def centered (f : Bundle n B) : Bundle n B := fun r => center B (f r)

theorem centered_eq (f : Bundle n B) : centered f = f - resetState f := rfl

theorem center_nomass (hb : 1 ≤ B) (f : Space B) : noMass (center B f) := by
  funext v
  change row (f-row f 1 1 • uniform B) 1 v = 0
  rw [row_sub,row_smul,coordinate_uniform Nat.zero_lt_one hb,ite_eq_left rfl,mul_one,
    Subsingleton.elim v 1,sub_self]

theorem uniform_range (B : ℕ) : bounded 0 (uniform B) := by
  intro d h
  have hd : d ∈ Icc 1 B := by_contra fun hn => h (row_out _ hn)
  have he : d = 1 := by
    by_contra hn
    apply h
    funext x
    rw [coordinate_uniform (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,ite_eq_right hn]
    rfl
  simp [he]

theorem Supports.centered (hf : Supports n Q f) (hq : 1 ≤ Q) :
    Supports n Q (center B f) :=
  hf.sub (((uniform_support n B).mono hq).smul _)

theorem center_bound (hb : 1 ≤ B) (f : Space B) : ‖center B f‖ ≤ 2*‖f‖ := by
  refine (norm_sub_le f (row f 1 1 • uniform B)).trans ?_
  rw [norm_smul,uniform_norm hb,mul_one,two_mul]
  exact add_le_add le_rfl (cap_norm f _ Nat.zero_lt_one 1)

theorem center_volume (hb : 1 ≤ B) (f : Bundle n B) : volume (centered f) ≤ 2*volume f := by
  rw [volume,volume,mul_sum]
  exact sum_le_sum fun r _ => center_bound hb _

theorem uniform_single (hn : 0 < n) (hb : 1 ≤ B) :
    volume (initialState hn B) = 1 := (volume_pin ..).trans (uniform_norm hb)

theorem initial_range (hn : 0 < n) (B : ℕ) (r : Div n) : bounded 0 (initialState hn B r) := by
  rw [initialState,pin]
  split
  · exact uniform_range _
  · exact fun d hd => False.elim (hd (by funext; apply row_zero))

theorem initial_support (hn : 0 < n) (B : ℕ) (r : Div n) :
    Supports (residual r) 1 (initialState hn B r) := by
  rw [initialState,pin]
  split
  · exact uniform_support _ _
  · exact supports_zero _ _ _

theorem capRow.center (hf : capRow f E) (hp : 0 ≤ E) (hb : 1 ≤ B) :
    capRow (Paper.center B f) E := by
  intro d hd x
  by_cases h : d = 1
  · subst d
    rw [show row _ 1 = _ from center_nomass hb f,Pi.zero_apply,norm_zero]
    exact hp
  by_cases hc : d ≤ B
  · change ‖row (f-row f 1 1 • uniform B) d x‖ ≤ _
    rw [row_sub,row_smul,coordinate_uniform hd hc,ite_eq_right h,mul_zero,sub_zero]
    exact hf _ hd x
  rw [row_out _ (fun h' => hc (mem_Icc.mp h').2),Pi.zero_apply,norm_zero]
  exact hp

theorem cap_wave (c : Cell) (B : ℕ) : capRow (wave B c) 1 := by
  intro d hd x
  by_cases hc : d ≤ B
  · have := NeZero.mk hd.ne'
    rw [row_wave _ hd hc,coordinate]
    split
    · exact (phase_norm _).le
    · simp
  rw [row_out _ (fun h' => hc (mem_Icc.mp h').2),Pi.zero_apply,norm_zero]
  exact zero_le_one


end

end Paper
end PierceResidues
