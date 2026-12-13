module

public import PierceWords
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.GCongr

/-!
# The independent law on an interval and its exponential moments

This module uses exact finite word probabilities. The generating function
for arbitrary digit weights factors into the generating functions of
independent inclusions of probability 1/(a+1).
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real

noncomputable section

def words (A X : ℕ) := (Ico A X).powerset

def mass (A X : ℕ) (u : Finset ℕ) : ℝ := (A : ℝ) / (X * (product u : ℝ))

variable {A X Y : ℕ} {u : Finset ℕ}

theorem mem_words : u ∈ words A X ↔ u ⊆ Ico A X := mem_powerset

theorem words_sub (hA : 1 ≤ A) (hu : u ∈ words A X) : u ⊆ Ico 1 X :=
  (mem_words.mp hu).trans (Ico_subset_Ico hA le_rfl)

theorem mass_nonneg (A X : ℕ) (u : Finset ℕ) : 0 ≤ mass A X u := by
  unfold mass
  positivity

theorem mass_pos (hA : 1 ≤ A) (hX : A ≤ X) (hu : u ∈ words A X) : 0 < mass A X u := by
  have hp := product_pos (words_sub hA hu)
  have := hA.trans hX
  unfold mass
  positivity

theorem mass_mul (hA : 1 ≤ A) (hY : A ≤ Y) (hu : u ∈ words A Y)
    {v : Finset ℕ} (hv : v ∈ words Y X) :
    mass A X (u ∪ v) = mass A Y u * mass Y X v := by
  have hd : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (mem_Ico.mp (mem_words.mp hu ha)).2.not_ge (mem_Ico.mp (mem_words.mp hv hb)).1
  have hy : (Y : ℝ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 from by omega)
  unfold mass product
  rw [prod_union hd, Nat.cast_mul]
  field_simp

theorem telescope (hA : 1 ≤ A) (hX : A ≤ X) :
    ∏ a ∈ Ico A X, (((a : ℝ) + 1) / a) = (X : ℝ) / A := by
  induction X, hX using Nat.le_induction with
  | base => simp [div_self (by positivity : (A : ℝ) ≠ 0)]
  | succ X hX ih =>
    have hx := hA.trans hX
    rw [prod_Ico_succ_top hX, ih, Nat.cast_add_one]
    field_simp

theorem generating (hA : 1 ≤ A) (hX : A ≤ X) (f : ℕ → ℝ) :
    ∑ u ∈ words A X, mass A X u * ∏ a ∈ u, f a =
    ∏ a ∈ Ico A X, (1 + (f a - 1) / ((a : ℝ) + 1)) := by
  have hx := hA.trans hX
  calc
    _ = (A : ℝ) / X * ∏ a ∈ Ico A X, (1 + f a / a) := by
      rw [prod_one_add, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mass, product, Nat.cast_prod, prod_div_distrib]
      ring
    _ = (A : ℝ) / X * ∏ a ∈ Ico A X,
        (((a : ℝ) + 1) / a * (1 + (f a - 1) / ((a : ℝ) + 1))) := by
      congr 1
      refine prod_congr rfl fun a ha => ?_
      have h : 1 ≤ a := hA.trans (mem_Ico.mp ha).1
      field_simp
      ring
    _ = _ := by
      rw [prod_mul_distrib, telescope hA hX, ← mul_assoc]
      field_simp

theorem mass_sum (hA : 1 ≤ A) (hX : A ≤ X) : ∑ u ∈ words A X, mass A X u = 1 := by
  simpa using generating hA hX (fun _ => 1)

def mu (A X : ℕ) : ℝ := ∑ a ∈ Ico A X, (1 : ℝ) / (a + 1)

theorem moment (hA : 1 ≤ A) (hX : A ≤ X) {z : ℝ} (hz : 0 ≤ z) :
    ∑ u ∈ words A X, mass A X u * z ^ u.card ≤ exp ((z-1) * mu A X) := by
  have eq := generating hA hX (fun _ => z)
  simp only [prod_const] at eq
  rw [eq, mu, mul_sum, Real.exp_sum]
  apply prod_le_prod₀
  · intro a _
    have hp : 0 < (a : ℝ) + 1 := by positivity
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) a]
  · intro a _
    simpa only [mul_one_div, add_comm] using Real.add_one_le_exp ((z-1) / ((a : ℝ) + 1))

theorem mu_bounds (hA : 1 ≤ A) (hX : A ≤ X) :
    log (X : ℝ) - log (A : ℝ) - 1 ≤ mu A X ∧
    mu A X ≤ log (X : ℝ) - log (A : ℝ) := by
  have hx := hA.trans hX
  have logsum := sum_Ico_sub (fun k : ℕ => log (k : ℝ)) hX
  have aux (a : ℕ) (h : 1 ≤ a) :
      1 / ((a : ℝ) + 1) ≤ log ((a : ℝ) + 1) - log (a : ℝ) ∧
      log ((a : ℝ) + 1) - log (a : ℝ) ≤ 1 / (a : ℝ) := by
    rw [← log_div (by positivity) (by positivity)]
    have hp : 0 < ((a : ℝ) + 1) / a := by positivity
    constructor
    · refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
      rw [inv_div]
      field_simp
      linarith
    · refine (log_le_sub_one_of_pos hp).trans ?_
      field_simp
      linarith
  unfold mu
  constructor
  · have b : (∑ a ∈ Ico A X, 1 / (a : ℝ)) ≤
        (∑ a ∈ Ico A X, 1 / ((a : ℝ) + 1)) + 1 := by
      have h := sum_Ico_sub (fun k : ℕ => 1 / (k : ℝ)) hX
      simp only [Nat.cast_add_one, sum_sub_distrib] at h
      have : (1 : ℝ) / A ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hA)
      linarith [show 0 ≤ (1 : ℝ) / X by positivity]
    rw [← logsum, sub_le_iff_le_add]
    refine le_trans (sum_le_sum ?_) b
    intro a ha
    simpa only [Nat.cast_add_one] using (aux a (hA.trans (mem_Ico.mp ha).1)).2
  · rw [← logsum]
    refine sum_le_sum fun a ha => ?_
    simpa only [Nat.cast_add_one] using (aux a (hA.trans (mem_Ico.mp ha).1)).1


/-- Exponential lower tail for the count in any interval. -/
theorem count_lower_tail (hA : 1 ≤ A) (hX : A ≤ X) (j : ℕ) {z : ℝ} (hz : 0 < z)
    (hz' : z ≤ 1) :
    ∑ u ∈ words A X with u.card ≤ j, mass A X u ≤
      exp ((z - 1) * mu A X - j * log z) := by
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hz, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ (moment hA hX hz.le)
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ =>
      mul_nonneg (mass_nonneg _ _ _) (by positivity)))
  intro u hu
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hz' (mem_filter.mp hu).2)
    (mass_nonneg _ _ _)

/-- The numerical lower-tail estimate used on both sides of the square-root cutoff. -/
theorem small_count (hX : 1 ≤ X) (j : ℕ) (hj : 1.02 * j ≤ log (X : ℝ)) :
    ∑ u ∈ words 1 X with u.card ≤ j, mass 1 X u ≤ exp (0.01 - log (X : ℝ) / 20000) := by
  refine (count_lower_tail le_rfl hX j (z := 0.99) (by norm_num) (by norm_num)).trans
    (Real.exp_le_exp.mpr ?_)
  have hl := Real.one_sub_inv_le_log_of_pos (x := 0.99) (by norm_num)
  have hm := (mu_bounds le_rfl hX).1
  rw [Nat.cast_one, Real.log_one, sub_zero] at hm
  have hj' := Nat.cast_nonneg (α := ℝ) j
  linarith [mul_le_mul_of_nonneg_left hl hj']

end

end Paper
end PierceResidues
