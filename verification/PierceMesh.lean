module

public import PierceTiling

/-!
# Constructing a bin of prescribed relative width
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def mesh (ξ T : ℝ) (Y : ℕ) := (Y:ℝ)*growth T (-gamma ξ)

theorem Scale.mesh_lower (s : Scale ξ T) (hy : 0 < Y) (hl : 0.9*T ≤ log Y) :
    2 ≤ mesh ξ T Y := by
  have h := (growth_lower hy).mpr hl
  refine (s.cheap_const (by norm_num)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h (growth_pos ..).le))
  rw [growth_mul]
  exact (growth_le s.time).mpr (by linarith [s.sizes.1,s.sizes.2,s.small])

theorem Scale.mesh_upper (s : Scale ξ T) (Y : ℕ) : 8*mesh ξ T Y ≤ Y := by
  rw [mesh,mul_left_comm,← growth_inv]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv,div_le_one (growth_pos ..)]
  exact s.cheap_const (by norm_num)

theorem bin_lower (hy : 0 < Y) (hr : Y ≤ R) :
    ((R:ℝ)-Y)/R ≤ binMass Y R := by
  have hh : ((R:ℝ)-Y)/R = ∑ _ ∈ Ico Y R, 1/(R:ℝ) := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hr,mul_one_div]
  rw [hh]
  exact sum_le_sum fun i hi => one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (hy.trans_le (mem_Ico.mp hi).1)) (Nat.cast_le.mpr (mem_Ico.mp hi).2.le)

theorem bin_upper (hy : 0 < Y) (hr : Y ≤ R) :
    binMass Y R ≤ ((R:ℝ)-Y)/Y := by
  have hh : ((R:ℝ)-Y)/Y = ∑ _ ∈ Ico Y R, 1/(Y:ℝ) := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hr,mul_one_div]
  rw [hh]
  exact sum_le_sum fun _ hi => one_div_le_one_div_of_le
    (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr (mem_Ico.mp hi).1)

theorem make_slot (s : Scale ξ T) (hy : 0 < Y) (hl : 0.9*T ≤ log Y)
    (ht : log R ≤ T) (hh : mesh ξ T Y ≤ (R:ℝ)-Y) (hu : (R:ℝ)-Y ≤ 8*mesh ξ T Y) :
    ∃ J : Slot ξ T, J.Y = Y ∧ J.R = R ∧ binMass J.Y J.R ≤ 8*growth T (-gamma ξ) := by
  have hl' := s.mesh_lower hy hl
  have hr : Y < R := Nat.cast_lt.mp (show (Y:ℝ) < R by linarith)
  have hb : R ≤ 2*Y := by
    exact_mod_cast (show (R:ℝ) ≤ 2*Y by linarith [s.mesh_upper Y])
  have hn : 1 ≤ growth T (3*gamma ξ) * binMass Y R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_trans (div_le_div_of_nonneg_right hh (by positivity)) (bin_lower hy hr.le))
      (growth_pos ..).le)
    have hp := hy.trans hr
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mesh,
      mul_left_comm,growth_mul]
    refine (show (R:ℝ) ≤ Y*2 by rw [mul_comm]; exact_mod_cast hb).trans
      (mul_le_mul_of_nonneg_left ((s.cheap_const (by norm_num)).trans
        ((growth_le s.time).mpr (by linarith [s.gamma_pos]))) (by positivity))
  refine ⟨⟨Y,R,hy,hr,hb,hl,ht,hn⟩,rfl,rfl,(bin_upper hy hr.le).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact hu.trans (le_of_eq (by unfold mesh; ring))

theorem cut_exists (s : Scale ξ T) (hy : 0 < Y) (hl : 0.9*T ≤ log Y)
    (hr : 8*mesh ξ T Y < (R:ℝ)-Y) :
    ∃ X : ℕ, Y < X ∧ X < R ∧ mesh ξ T Y ≤ (X:ℝ)-Y ∧
      (X:ℝ)-Y ≤ 2*mesh ξ T Y ∧ mesh ξ T X ≤ (R:ℝ)-X := by
  let X := Y + ⌈mesh ξ T Y⌉₊
  have hm := s.mesh_lower hy hl
  have h1 : mesh ξ T Y ≤ (X:ℝ)-Y := by simp only [X,Nat.cast_add,add_sub_cancel_left,Nat.le_ceil]
  have h2 : (X:ℝ)-Y ≤ 2*mesh ξ T Y := by
    simp only [X,Nat.cast_add,add_sub_cancel_left]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ mesh ξ T Y)]
  have h3 : (X:ℝ) ≤ 2*Y := by linarith [s.mesh_upper Y]
  have h4 : mesh ξ T X ≤ 2*mesh ξ T Y := by
    rw [mesh,mesh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (growth_pos ..).le
  exact ⟨X,Nat.cast_lt.mp (show (Y:ℝ) < X by linarith),
    Nat.cast_lt.mp (show (X:ℝ) < R by linarith),h1,h2,by linarith⟩


end

end Paper
end PierceResidues
