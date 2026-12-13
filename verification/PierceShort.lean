module

public import PierceIndependent
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Short expansions

For j² ≤ (log N)/16 we choose a cutoff so that the extra grid point in
each closed word cylinder costs at most its independent mass. The argument
is unconditional and includes the reduced grid.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X j : ℕ} {s : Finset ℕ}

def short (N j : ℕ) (s : Finset ℕ) := s.filter fun m => len N m ≤ j

def freq (N j : ℕ) (s : Finset ℕ) : ℝ := ((short N j s).card : ℝ) / s.card

theorem short_cover (hs : s ⊆ full N) (hX : 1 ≤ X) (hc : X ^ (j+1) ≤ N) :
    ((short N j s).card : ℝ) ≤ 2 * N * ∑ u ∈ words 1 X with u.card ≤ j, mass 1 X u := by
  let t := (words 1 X).filter fun u => u.card ≤ j
  have sub : short N j s ⊆ full N := (filter_subset _ _).trans hs
  have mt : Set.MapsTo (digits N X) ↑(short N j s) ↑t := by
    intro m hm
    have hn : m ≤ N := (mem_Icc.mp (sub hm)).2
    exact mem_filter.mpr ⟨mem_words.mpr (digits_subset hX hn),
      (digits_le_len hX hn).trans (mem_filter.mp hm).2⟩
  rw [card_eq_sum_card_fiberwise mt, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hw, hj⟩ := mem_filter.mp hu
  refine (cylinder_bound hX ((filter_subset _ _).trans sub)
    (w := u) fun m hm => (mem_filter.mp hm).2).trans ?_
  have hp := product_pos (mem_words.mp hw)
  have hd : X * product u ≤ N := by
    rw [pow_succ'] at hc
    exact (Nat.mul_le_mul_left _ ((product_le (mem_words.mp hw)).trans
      (Nat.pow_le_pow_right hX hj))).trans hc
  have one : 1 ≤ (N : ℝ) / (X * (product u : ℝ)) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hd)
  rw [mass, Nat.cast_one]
  convert add_le_add le_rfl one using 1
  ring

/-- Rounding a real logarithmic cutoff costs at most 1 on log scale. -/
theorem round_cut {y : ℝ} (hy : 0 < y) :
    2 ≤ ⌈exp y⌉₊ ∧ y ≤ log (⌈exp y⌉₊ : ℝ) ∧ log (⌈exp y⌉₊ : ℝ) ≤ y + 1 := by
  have he : 1 < exp y := Real.one_lt_exp_iff.mpr hy
  have hc := Nat.le_ceil (exp y)
  have hl : 1 < (⌈exp y⌉₊ : ℝ) := he.trans_le hc
  refine ⟨by exact_mod_cast hl, (Real.le_log_iff_exp_le (by linarith)).mpr hc,
    (Real.log_le_iff_le_exp (by linarith)).mpr ?_⟩
  have hh := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith [Nat.ceil_lt_add_one (Real.exp_pos y).le]

theorem short_log_choice {L : ℝ} (hj : 1 ≤ (j : ℝ)) (h : 16 * (j : ℝ)^2 ≤ L) :
    1.02 * j ≤ L / (4 * j) ∧ (j + 1 : ℝ) * (L / (4 * j) + 1) ≤ L := by
  have hp : (0 : ℝ) < j := by linarith
  have hj2 : (j : ℝ) ≤ (j : ℝ)^2 := by nlinarith
  have hy : (1 : ℝ) ≤ L / (4 * j) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  constructor
  · exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  · calc
      _ ≤ (2 * j : ℝ) * (2 * (L / (4 * j))) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = L := by field_simp; ring

theorem short_unrestricted (hN : 1 ≤ N) (hs : s ⊆ full N) (hj : 1 ≤ j)
    (h : 16 * (j : ℝ)^2 ≤ log (N : ℝ)) :
    ((short N j s).card : ℝ) ≤ 2 * N * exp (0.01 - (log (N : ℝ) / j) / 80000) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  obtain ⟨lo, hi⟩ := short_log_choice hj' h
  let X := ⌈exp (log (N : ℝ) / (4 * j))⌉₊
  obtain ⟨hX, h1, h2⟩ := round_cut (show 0 < log (N : ℝ) / (4 * j) from
    (by positivity : (0 : ℝ) < 1.02 * j).trans_le lo)
  have ok : 1 ≤ X := le_trans (by decide) hX
  have hx : 0 < (X : ℝ) := by positivity
  have b : (X : ℝ) ^ (j+1) ≤ N := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Nat.cast_add_one]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ j + 1)).trans hi
  refine (short_cover hs ok (by exact_mod_cast b : X ^ (j+1) ≤ N)).trans ?_
  refine mul_le_mul_of_nonneg_left ((small_count ok j (lo.trans h1)).trans
    (Real.exp_le_exp.mpr ?_)) (by positivity)
  rw [show log (N : ℝ) / j / 80000 = log (N : ℝ) / (4 * j) / 20000 by ring]
  linarith

/- The following five estimates are adapted from PierceLengthMean/Main.lean. -/
theorem prod_le_card_mul_prod_sub (S : Finset ℕ) :
    (∀ x ∈ S, 2 ≤ x) → ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    intro h2
    have hms : m ∉ s := fun hm => lt_irrefl _ (hlt m hm)
    have ih' := ih (fun x hx => h2 x (Finset.mem_insert_of_mem hx))
    have hsub : s ⊆ Finset.Ico 2 m := by
      intro x hx
      exact Finset.mem_Ico.2 ⟨h2 x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hcard : s.card ≤ m - 2 := by
      simpa using Finset.card_le_card hsub
    have hm2 : 2 ≤ m := h2 m (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hms, Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk : s.card + 1 ≤ m' := by omega
    simp only [Nat.add_sub_cancel]
    set P := ∏ p ∈ s, p
    set Q := ∏ p ∈ s, (p - 1)
    have h1 : (m' + 1) * P ≤ (m' + 1) * ((s.card + 1) * Q) := Nat.mul_le_mul_left _ ih'
    have h2' : (m' + 1) * (s.card + 1) ≤ (s.card + 1 + 1) * m' := by nlinarith
    calc (m' + 1) * P ≤ (m' + 1) * ((s.card + 1) * Q) := h1
      _ = ((m' + 1) * (s.card + 1)) * Q := by ring
      _ ≤ ((s.card + 1 + 1) * m') * Q := Nat.mul_le_mul_right _ h2'
      _ = (s.card + 1 + 1) * (m' * Q) := by ring

theorem card_reduced_eq (a : ℕ) : (reduced a).card = Nat.totient a := by
  rw [← Nat.filter_coprime_Ico_eq_totient a 1]
  unfold reduced full
  have : Finset.Icc 1 a = Finset.Ico 1 (1 + a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]

theorem le_totient_mul (a : ℕ) : a ≤ Nat.totient a * (a.primeFactors.card + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have key := Nat.totient_mul_prod_primeFactors a
  have hP := prod_le_card_mul_prod_sub a.primeFactors
    (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
  have hpos : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos (fun x hx => (Nat.prime_of_mem_primeFactors hx).pos)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc a * ∏ p ∈ a.primeFactors, p
      ≤ a * ((a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hP
    _ = (a.primeFactors.card + 1) * (a * ∏ p ∈ a.primeFactors, (p - 1)) := by ring
    _ = (a.primeFactors.card + 1) * (Nat.totient a * ∏ p ∈ a.primeFactors, p) := by rw [key]
    _ = Nat.totient a * (a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, p := by ring

theorem card_primeFactors_le_logb (a : ℕ) (ha : 1 ≤ a) :
    (a.primeFactors.card : ℝ) ≤ logb 2 a := by
  have h1 : 2 ^ a.primeFactors.card ≤ ∏ p ∈ a.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
  have h2 : ∏ p ∈ a.primeFactors, p ≤ a :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd a)
  have h3 : ((2 : ℝ) ^ a.primeFactors.card) ≤ a := by exact_mod_cast h1.trans h2
  rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast ha), Real.rpow_natCast]
  exact h3

theorem card_reduced_ge (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) ≤ ((reduced a).card : ℝ) * (logb 2 a + 1) := by
  rw [card_reduced_eq]
  have h1 : (a : ℝ) ≤ (Nat.totient a : ℝ) * ((a.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast le_totient_mul a
  have h2 := card_primeFactors_le_logb a ha
  calc (a : ℝ) ≤ (Nat.totient a : ℝ) * ((a.primeFactors.card : ℝ) + 1) := h1
    _ ≤ (Nat.totient a : ℝ) * (logb 2 a + 1) := by gcongr

/-- The two sets of numerators in Theorem 1.1. -/
def Grid (N : ℕ) (s : Finset ℕ) : Prop := s = full N ∨ s = reduced N

theorem Grid.sub (hs : Grid N s) : s ⊆ full N := by
  rcases hs with rfl | rfl
  · exact subset_rfl
  · exact filter_subset _ _

theorem Grid.pos (hs : Grid N s) (hN : 1 ≤ N) : 0 < (s.card : ℝ) := by
  have one : 1 ∈ s := by
    rcases hs with rfl | rfl <;> simp [reduced, full, hN]
  exact_mod_cast Finset.card_pos.mpr ⟨1, one⟩

theorem Grid.ratio (hs : Grid N s) (hN : 1 ≤ N) :
    (N : ℝ) ≤ s.card * (2 * log (N : ℝ) + 1) := by
  have hl : 0 ≤ log (N : ℝ) := Real.log_natCast_nonneg _
  rcases hs with rfl | rfl
  · rw [full_card]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · refine (card_reduced_ge N hN).trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
      (by positivity))
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have l := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left l hl]

/-- In the short range the square of the decay parameter absorbs the cost
of conditioning on coprimality. -/
theorem short_ratio_bound {L t : ℝ} (ht : 1 ≤ t) (h : 16 * t ^ 2 ≤ L) :
    2 * L + 1 ≤ 2 * 160000^2 * exp (L / t / 160000) := by
  have hl : 16 ≤ L := by nlinarith
  have hp : 0 < t := by linarith
  have hq : 2 * L + 1 ≤ (L / t) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 2 * L + 1)]
  have aux := Real.pow_div_factorial_le_exp (L / t / 160000)
    (div_nonneg (div_nonneg (by linarith) hp.le) (by norm_num)) 2
  norm_num at aux
  linarith

def shortConstant : ℝ := (2 * 160000^2) * 2 * exp 0.01

theorem shortConstant_pos : 0 < shortConstant := by
  unfold shortConstant
  positivity

/-- Unconditional, for every denominator and every positive integer in the short range. -/
theorem short_tail (hN : 1 ≤ N) (hs : Grid N s) (hj : 1 ≤ j)
    (h : 16 * (j : ℝ)^2 ≤ log (N : ℝ)) :
    freq N j s ≤ shortConstant * exp (-(log (N : ℝ) / j) / 160000) := by
  have aux := short_ratio_bound (by exact_mod_cast hj : 1 ≤ (j : ℝ)) h
  have hratio := (hs.ratio hN).trans (mul_le_mul_of_nonneg_left aux (by positivity))
  rw [freq, div_le_iff₀ (hs.pos hN)]
  refine (short_unrestricted hN hs.sub hj h).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)) ?_
  unfold shortConstant
  let r := log (N : ℝ) / j
  have eq : exp (r / 160000) * exp (0.01 - r / 80000) = exp 0.01 * exp (-r / 160000) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold r at eq
  exact le_of_eq (by linear_combination (2 * 160000^2 * 2 * s.card) * eq)

end

end Paper
end PierceResidues
