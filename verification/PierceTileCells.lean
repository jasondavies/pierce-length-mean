module

public import PierceMesh

/-!
# Partitioning complete cells into bins at one scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i k : ℕ}

theorem tile_in_cell (s : Scale ξ T) (hd : 2 ≤ D) (hl : D^i ≤ Y) (hc : R ≤ D^(i+1))
    (ht : 0.9*T ≤ log Y) (hu : log R ≤ T) (hw : mesh ξ T Y ≤ (R:ℝ)-Y)
    (hv : (R:ℝ)-Y ≤ 8*mesh ξ T Y) :
    Nonempty (Tiling D ξ T Y R) := by
  have hp := (Nat.one_le_pow i D (show 0 < D by omega)).trans hl
  obtain ⟨J,rfl,rfl,hn⟩ := make_slot s hp ht hu hw hv
  refine ⟨Tiling.singleton D J ?_ hn⟩
  intro a ha
  obtain ⟨ha,he⟩ := mem_Ico.mp ha
  have h₁ : Nat.log D a = i :=
    (Nat.log_eq_iff (.inr ⟨hd, by omega⟩)).mpr ⟨hl.trans ha,he.trans_le hc⟩
  have h₂ : Nat.log D J.Y = i :=
    (Nat.log_eq_iff (.inr ⟨hd, by omega⟩)).mpr ⟨hl,J.order.trans_le hc⟩
  exact h₁.trans h₂.symm

theorem tile_remainder {Y : ℕ} (s : Scale ξ T) (hd : 2 ≤ D) (hl : D^i ≤ Y) (hc : R ≤ D^(i+1))
    (ht : 0.9*T ≤ log Y) (hu : log R ≤ T) (hw : mesh ξ T Y ≤ (R:ℝ)-Y) :
    Nonempty (Tiling D ξ T Y R) := by
  by_cases hv : (R:ℝ)-Y ≤ 8*mesh ξ T Y
  · exact tile_in_cell s hd hl hc ht hu hw hv
  have hp := (Nat.one_le_pow i D (show 0 < D by omega)).trans hl
  obtain ⟨X,h1,h2,h3,h4,h5⟩ := cut_exists s hp ht (not_le.mp hv)
  have h6 := log_le_log (Nat.cast_pos.mpr (show 0 < X by omega)) (Nat.cast_le.mpr h2.le)
  obtain ⟨P⟩ := tile_in_cell s hd hl (h2.le.trans hc) ht (h6.trans hu) h3 (by linarith [s.mesh_lower hp ht])
  have hx := log_le_log (Nat.cast_pos.mpr (show 0 < Y from hp)) (Nat.cast_le.mpr h1.le)
  obtain ⟨Q⟩ := tile_remainder s hd (hl.trans h1.le) hc (ht.trans hx) hu h5
  exact ⟨P.glue Q⟩
termination_by R-Y
decreasing_by omega

theorem tile_cell (s : Scale ξ T) (hd : 2 ≤ D)
    (ht : 0.9*T ≤ log (↑(D^i):ℝ)) (hu : log (↑(D^(i+1)):ℝ) ≤ T) :
    Nonempty (Tiling D ξ T (D^i) (D^(i+1))) := by
  refine tile_remainder s hd le_rfl le_rfl ht hu ?_
  have h : 2*D^i ≤ D^(i+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd
  have he : 2*(↑(D^i):ℝ) ≤ (↑(D^(i+1)):ℝ) := by exact_mod_cast h
  linarith [s.mesh_upper (D^i),Nat.cast_nonneg (α := ℝ) (D^i)]

theorem tile_cells (s : Scale ξ T) (hd : 2 ≤ D) (hi : i ≤ k)
    (ht : 0.9*T ≤ log (↑(D^i):ℝ)) (hu : log (↑(D^k):ℝ) ≤ T) :
    Nonempty (Tiling D ξ T (D^i) (D^k)) := by
  induction k,hi using Nat.le_induction with
  | base => exact ⟨Tiling.empty D ξ (Nat.one_le_pow _ _ (by omega)) hu⟩
  | succ k hk ih =>
    have h1 := level_mono hk D
    have h2 := level_mono (Nat.le_succ k) D
    simp only [← level_eq] at h1 h2
    obtain ⟨P⟩ := ih (h2.trans hu)
    obtain ⟨Q⟩ := tile_cell s hd (ht.trans h1) hu
    exact ⟨P.glue Q⟩


end

end Paper
end PierceResidues
