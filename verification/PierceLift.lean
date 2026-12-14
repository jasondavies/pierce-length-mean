module

public import PierceTokens

/-!
# Physical coordinates and the list of removed factors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n R A a j : ℕ} {x y : ℤ} {u l : List ℕ}

/-- Successive gcd removals, in chronological order. -/
def removals (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: u => Nat.gcd n a :: removals (denominator n a) u

def evolve (n : ℕ) (x : ℤ) : List ℕ → ℤ
  | [] => x
  | a :: u => evolve (denominator n a) (update n a x) u

def divisorCost (u : List ℕ) := (u.map tau).prod

theorem removals_prod (hn : 0 < n) (u : List ℕ) :
    (removals n u).prod = Nat.gcd n u.prod := by
  induction u generalizing n with
  | nil => simp [removals]
  | cons a u ih =>
    rw [removals, List.prod_cons, ih (den_pos hn _), List.prod_cons, split_gcd hn]
    rfl

theorem removals_length (n : ℕ) (u : List ℕ) : (removals n u).length = u.length := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih => simp only [removals, List.length_cons, ih]

theorem removals_mem (hA : 1 ≤ A) (hu : Valid A R u) (n : ℕ) :
    removals n u ∈ pieces R u.length := by
  induction u generalizing n A with
  | nil => simp [removals, pieces]
  | cons a u ih =>
    obtain ⟨h1,h2⟩ := mem_Ico.mp (valid_mem hu (List.mem_cons_self ..))
    rw [removals, List.length_cons, pieces]
    have hp : 0 < a := hA.trans h1
    exact mem_image.mpr ⟨(_, _),mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right n hp, (Nat.gcd_le_right n hp).trans h2.le⟩,
        ih (Nat.succ_pos _) hu.2 _⟩, rfl⟩

theorem snoc_removals (hn : 0 < n) (u : List ℕ) (a : ℕ) :
    removals n (u ++ [a]) = removals n u ++ [Nat.gcd (denominator n u.prod) a] := by
  induction u generalizing n with
  | nil => simp [removals, denominator]
  | cons b u ih =>
    rw [List.cons_append, removals, removals, ih (den_pos hn _), List.prod_cons, den_mul hn]
    rfl

theorem snoc_evolve (hn : 0 < n) (x : ℤ) (u : List ℕ) (a : ℕ) :
    evolve n x (u ++ [a]) = update (denominator n u.prod) a (evolve n x u) := by
  induction u generalizing n x with
  | nil => simp [evolve, denominator]
  | cons b u ih =>
    rw [List.cons_append, evolve, evolve, ih (den_pos hn _), List.prod_cons, den_mul hn]

theorem snoc_charge (hn : 0 < n) (x : ℤ) (u : List ℕ) (a : ℕ) :
    charge n x (u ++ [a]) =
    charge n x u * #(choices (denominator n u.prod) a (evolve n x u)) := by
  induction u generalizing n x with
  | nil => simp [charge, evolve, denominator]
  | cons b u ih =>
    rw [List.cons_append, charge, charge, ih (den_pos hn _), List.prod_cons, den_mul hn,
      evolve, mul_assoc]

theorem lifted_affine (hn : 0 < n) (x : ℤ) (u : List ℕ) :
    (Nat.gcd n u.prod : ℤ) * evolve n x u = affine n x u := by
  induction u generalizing n x with
  | nil => simp [evolve, affine]
  | cons a u ih =>
    rw [evolve, List.prod_cons, split_gcd hn, Int.natCast_mul, mul_assoc, ← denominator,
      ih (den_pos hn _), affine_cons, affine_formula, affine_formula u (n:ℤ)]
    have hn' : (Nat.gcd n a : ℤ) * (denominator n a : ℤ) = n := by
      rw [← Int.natCast_mul, denominator, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    linear_combination constant u * hn' + ((-1:ℤ)^u.length * u.prod) * update_scaled n a x

theorem evolve_formula (hn : 0 < n) (x : ℤ) (u : List ℕ) :
    evolve n x u = (denominator n u.prod:ℤ) * constant u +
      (-1:ℤ)^u.length * period n u.prod * x := by
  have h := Nat.gcd_pos_of_pos_left u.prod hn
  apply mul_left_cancel₀ (show (Nat.gcd n u.prod:ℤ) ≠ 0 by omega)
  rw [lifted_affine hn, affine_formula]
  have h1 : (Nat.gcd n u.prod:ℤ) * (denominator n u.prod:ℤ) = n := by
    rw [← Int.natCast_mul, denominator, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have h2 : (Nat.gcd n u.prod:ℤ) * (period n u.prod:ℤ) = u.prod := by
    rw [← Int.natCast_mul, period, Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  linear_combination -constant u * h1 - ((-1:ℤ)^u.length * x) * h2

theorem evolve_mod (hn : 0 < n) (u : List ℕ) :
    (∃ x : ℤ, evolve n x u = y) ↔
       y ≡ (denominator n u.prod : ℤ) * constant u [ZMOD (period n u.prod:ℤ)] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨x, rfl⟩
    rw [evolve_formula hn, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · rintro ⟨k, hk⟩
    refine ⟨(-1:ℤ)^u.length * k, ?_⟩
    have h : ((-1:ℤ)^u.length)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [evolve_formula hn]
    linear_combination -hk + (period n u.prod : ℤ) * k * h

theorem evolve_unique (hn : 0 < n) (hu : 0 < u.prod) :
    Function.Injective (fun x => evolve n x u) := by
  intro x y h
  have h1 := period_positive hu n
  simp only [evolve_formula hn, add_right_inj] at h
  exact mul_left_cancel₀ (by positivity) h

theorem valid_drop (hu : Valid A R (u ++ [a])) : Valid A R u ∧ (A ≤ a ∧ a < R) := by
  refine ⟨?_, mem_Ico.mp (valid_mem hu (by simp))⟩
  induction u generalizing A with
  | nil =>
    obtain ⟨h1,h2⟩ := mem_Ico.mp (valid_mem hu (by simp : a ∈ [] ++ [a]))
    exact h1.trans h2.le
  | cons b u ih =>
    rw [List.cons_append, Valid] at hu
    exact ⟨hu.1, ih hu.2⟩

end

end Paper
end PierceResidues
