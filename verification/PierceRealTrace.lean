module

public import PierceExpansion

/-!
# Real floor quotients on the open cylinders
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {l k : List ℕ} {x y z : ℝ}

/-- A real orbit ending strictly below the cutoff, with its successive
floor quotients written in order. -/
def RealTrace (C : ℕ) (x : ℝ) : List ℕ → ℝ → Prop
  | [], y => x = y ∧ 0 < y ∧ y < 1/(C:ℝ)
  | a::u, y => 1/(C:ℝ) < x ∧ ⌊1/x⌋₊ = a ∧ RealTrace C (1-a*x) u y

def inverseReal : List ℕ → ℝ → ℝ
  | [], y => y
  | a::u, y => (1 - inverseReal u y)/a

theorem RealTrace.inverse (h : RealTrace C x l y) (ha : 1 ≤ A) (hl : Valid A C l) :
    x = inverseReal l y ∧ 0 < y ∧ y < 1/(C:ℝ) := by
  induction l generalizing A x with
  | nil => exact h
  | cons a l ih =>
    rw [RealTrace] at h
    rw [Valid] at hl
    obtain ⟨he,h1,h2⟩ := ih h.2.2 (Nat.succ_pos a) hl.2
    have hp : 0 < a := ha.trans hl.1
    refine ⟨?_,h1,h2⟩
    rw [inverseReal,eq_div_iff (by positivity)]
    linarith

theorem inverseReal_trace (hl : Valid A C l) (ha : 1 ≤ A) (hy : 0 < y) (hc : y < 1/(C:ℝ)) :
    0 < inverseReal l y ∧ inverseReal l y < 1/(A:ℝ) ∧ RealTrace C (inverseReal l y) l y := by
  induction l generalizing A with
  | nil =>
    change A ≤ C at hl
    exact ⟨hy,hc.trans_le (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr hl)),rfl,hy,hc⟩
  | cons a l ih =>
    have h := (mem_Ico.mp (valid_mem hl List.mem_cons_self)).2
    rw [Valid] at hl
    obtain ⟨h1,h2,h3⟩ := ih hl.2 (Nat.succ_pos _)
    have hp : 0 < a := ha.trans hl.1
    have hp' : 0 < (a:ℝ) := by positivity
    let v := inverseReal l y
    let x := (1-v)/a
    have e : 1-(a:ℝ)*x = v := by unfold x; field_simp; ring
    have hi : x < 1/(a:ℝ) := by
      rw [lt_div_iff₀ hp']
      change 0 < v at h1
      linarith
    have lo : 1/((a:ℝ)+1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [Nat.cast_add_one,lt_div_iff₀ (by positivity)] at h2
      change v*((a:ℝ)+1) < 1 at h2
      apply lt_of_mul_lt_mul_left _ hp'.le
      linarith [congrArg (· * (a+1:ℝ)) e]
    have hx : 0 < x := lt_trans (by positivity) lo
    refine ⟨hx,hi.trans_le (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr hl.1)),?_⟩
    change RealTrace C x (a::l) y
    rw [RealTrace,e]
    refine ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast h : (a:ℝ)+1 ≤ C)) lo,?_,h3⟩
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [le_div_iff₀ hx,div_lt_iff₀ hx]
    rw [lt_div_iff₀ hp'] at hi
    rw [div_lt_iff₀ (by positivity)] at lo
    constructor <;> linarith

theorem RealTrace.unique (h : RealTrace C x l y) (g : RealTrace C x k z) :
    l = k ∧ y = z := by
  induction l generalizing x k with
  | nil =>
    rw [RealTrace] at h
    cases k with
    | nil =>
      rw [RealTrace] at g
      exact ⟨rfl,h.1.symm.trans g.1⟩
    | cons b k =>
      rw [RealTrace] at g
      exact (g.1.not_ge (h.1.le.trans h.2.2.le)).elim
  | cons a l ih =>
    rw [RealTrace] at h
    cases k with
    | nil =>
      rw [RealTrace] at g
      exact (h.1.not_ge (g.1.le.trans g.2.2.le)).elim
    | cons b k =>
      rw [RealTrace] at g
      have e := h.2.1.symm.trans g.2.1
      subst b
      obtain ⟨rfl,rfl⟩ := ih h.2.2 g.2.2
      exact ⟨rfl,rfl⟩


end

end Paper
end PierceResidues
