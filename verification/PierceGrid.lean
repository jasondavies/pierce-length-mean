module

public import PierceResidues
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
An open grid is cut out by strict inequalities. Given an increasing word
and a strictly interior output, the congruence in the paper is equivalent
to existence of a unique input following the ordinary remainder iteration.
-/

@[expose] public section

namespace PierceResidues

open Nat (gcd)

def Valid (A C : ℕ) : List ℕ → Prop
  | [] => A ≤ C
  | a :: u => A ≤ a ∧ Valid (a+1) C u

/-- Actual quotients and physical remainders, including the stop at the given word. -/
def Trace (N m : ℕ) : List ℕ → ℕ → Prop
  | [], y => m = y
  | a :: u, y => 0 < m ∧ N / m = a ∧ Trace N (N % m) u y

def affine (N m : ℤ) (u : List ℕ) : ℤ := u.foldl (fun x a => N - (a : ℤ) * x) m

def constant (u : List ℕ) : ℤ := affine 1 0 u

variable {A C N m y z : ℕ} {u : List ℕ}

theorem Valid.prod_pos (h : Valid A C u) (hA : 0 < A) : 0 < u.prod := by
  induction u generalizing A with
  | nil => simp
  | cons a u ih =>
    rw [Valid] at h
    rw [List.prod_cons]
    exact Nat.mul_pos (hA.trans_le h.1) (ih h.2 (Nat.succ_pos _))

theorem affine_cons (n x : ℤ) (a : ℕ) (u : List ℕ) :
    affine n x (a :: u) = affine n (n - (a : ℤ)*x) u := rfl

theorem affine_formula (u : List ℕ) (n x : ℤ) :
    affine n x u = n * constant u + (-1 : ℤ)^u.length * u.prod * x := by
  induction u generalizing n x with
  | nil => simp [constant, affine]
  | cons a u ih =>
    change affine n x (a :: u) = n * affine 1 0 (a :: u) + _
    rw [affine_cons, affine_cons, ih, ih, List.length_cons, pow_succ,
      List.prod_cons, Int.natCast_mul]
    ring

theorem Trace.value (h : Trace N m u y) : affine N m u = y := by
  induction u generalizing m with
  | nil => simp only [Trace] at h; subst m; rfl
  | cons a u ih =>
    rw [Trace] at h
    rw [affine_cons]
    have he : (N : ℤ) - (a : ℤ) * m = (N % m : ℕ) := by
      have hq : (N : ℤ) = (a : ℤ) * m + (N % m : ℕ) := by
        rw [← h.2.1, mul_comm, ← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
      linarith
    rw [he]
    exact ih h.2.2

/-- Reverse an arbitrary integer solution of the affine equation.
Positivity, strict inequalities and every floor quotient follow from the endpoint. -/
theorem inverse {x : ℤ} (hA : 0 < A) (hu : Valid A C u)
    (hy : 0 < y) (hC : C*y < N) (he : affine N x u = y) :
    ∃ m : ℕ, (m : ℤ) = x ∧ 0 < m ∧ A*m < N ∧ Trace N m u y := by
  induction u generalizing A x with
  | nil =>
    change x = (y : ℤ) at he
    change A ≤ C at hu
    exact ⟨y, he.symm, hy, (Nat.mul_le_mul_right y hu).trans_lt hC, rfl⟩
  | cons a u ih =>
    rw [Valid] at hu
    rw [affine_cons] at he
    obtain ⟨r, hr, hr0, hb, ht⟩ := ih (Nat.succ_pos a) hu.2 he
    have ha : 0 < a := hA.trans_le hu.1
    have hcast : ((a : ℤ) + 1) * r < (N : ℤ) := by exact_mod_cast hb
    have haq : (0 : ℤ) < a := by exact_mod_cast ha
    have hx : (r : ℤ) < x := by
      apply Int.lt_of_mul_lt_mul_left _ haq.le
      linarith
    let m := x.toNat
    have hm : (m : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hrm : r < m := by omega
    have e : N = a*m + r := by
      have : (N : ℤ) = (a : ℤ)*m + r := by rw [hm]; linarith
      exact_mod_cast this
    have lo : a*m < N := by omega
    have hi : N < (a+1)*m := by rw [add_mul, one_mul]; omega
    have hq := Nat.div_eq_of_lt_le lo.le hi
    have hmod : N % m = r := by
      rw [Nat.mod_eq_sub_mul_div, hq, mul_comm]
      omega
    refine ⟨m, hm, hr0.trans hrm, (Nat.mul_le_mul_right m hu.1).trans_lt lo, ?_⟩
    rw [Trace, hmod]
    exact ⟨hr0.trans hrm, hq, ht⟩


theorem scaled_formula (N : ℕ) (u : List ℕ) (x : ℤ) :
    affine N x u = (gcd N u.prod : ℤ) *
      ((denominator N u.prod : ℤ) * constant u +
       (-1 : ℤ)^u.length * (period N u.prod : ℤ) * x) := by
  have hn : (gcd N u.prod : ℤ) * denominator N u.prod = (N : ℤ) := by
    rw [← Int.natCast_mul, denominator, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hp : (gcd N u.prod : ℤ) * period N u.prod = (u.prod : ℤ) := by
    rw [← Int.natCast_mul, period, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [affine_formula]
  conv_lhs => rw [← hn, ← hp]
  ring

theorem inverse_unique {x x' : ℕ} (hu : 0 < u.prod)
    (h : Trace N x u y) (h' : Trace N x' u y) : x = x' := by
  have e := h.value.trans h'.value.symm
  rw [affine_formula, affine_formula] at e
  have hn : (-1 : ℤ) ^ u.length * u.prod ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  exact Int.natCast_inj.mp (mul_left_cancel₀ hn (add_left_cancel e))

/-- Open-grid equivalence for a fixed denominator and digit list.
The physical remainder is the reduced output z times the common factor. -/
theorem grid_iff (hN : 0 < N) (hA : 0 < A) (hu : Valid A C u)
    (hz : 0 < z) (hc : C*z < denominator N u.prod) :
    (z : ℤ) ≡ (denominator N u.prod : ℤ) * constant u [ZMOD (period N u.prod : ℤ)] ↔
      ∃! m : ℕ, 0 < m ∧ A*m < N ∧ Trace N m u (gcd N u.prod * z) := by
  let t := gcd N u.prod
  let b := period N u.prod
  let d := denominator N u.prod
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hN
  have hnt : t * d = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hsq : (-1 : ℤ)^u.length * (-1 : ℤ)^u.length = 1 := by
    rw [← mul_pow]; simp
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    let x := -((-1 : ℤ)^u.length * q)
    have eq : (d : ℤ) * constant u + (-1 : ℤ)^u.length * b * x = (z : ℤ) := by
      change (d : ℤ) * constant u - z = (b : ℤ) * q at hq
      have f : (-1 : ℤ)^u.length * b * x =
          -(((-1 : ℤ)^u.length * (-1 : ℤ)^u.length) * (b : ℤ) * q) := by
        unfold x
        ring
      rw [f, hsq]
      linarith
    have he : affine N x u = ((t*z : ℕ) : ℤ) := by
      rw [scaled_formula N, Int.natCast_mul, eq]
    have hb : C*(t*z) < N := by
      rw [mul_left_comm, ← hnt]
      exact Nat.mul_lt_mul_of_pos_left hc ht
    obtain ⟨m, _, hm, hm', ht'⟩ := inverse hA hu (Nat.mul_pos ht hz) hb he
    exact ⟨m, ⟨hm, hm', ht'⟩, fun _ h => inverse_unique (hu.prod_pos hA) h.2.2 ht'⟩
  · rintro ⟨m, ⟨_, _, h⟩, _⟩
    have he := h.value
    rw [scaled_formula N, Int.natCast_mul] at he
    have e := mul_left_cancel₀ (show (gcd N u.prod : ℤ) ≠ 0 by unfold t at ht; omega) he
    refine ⟨-((-1 : ℤ)^u.length * m), ?_⟩
    linarith

end PierceResidues
