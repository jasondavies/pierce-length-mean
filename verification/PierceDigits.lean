module

public import PierceEnding
public import Mathlib.NumberTheory.Divisors

/-!
Specialization of the common-ending bound to the cutoffs and gcds in the
Pierce expansion. A digit test may depend on the entering divisor.
-/

@[expose] public section

namespace PierceResidues

open Finset
open Nat (gcd lcm)

noncomputable section

variable {n C h : ℕ}

/-- Uniform Z is represented by 1, ..., n. -/
def mult (d z : ℕ) : ℝ := if d ∣ z + 1 then 1 else 0

theorem divisible_sum (hn : 0 < n) (hh : h ∣ n) :
    ∑ z : Fin n, mult h z = (n : ℝ) / h := by
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hh hn
  rw [Fin.sum_univ_eq_sum_range (mult h)]
  change ∑ i ∈ range n, (if h ∣ i + 1 then (1 : ℝ) else 0) = _
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_one]
  exact (eq_div_iff (by positivity : (h : ℝ) ≠ 0)).mpr (by exact_mod_cast Nat.div_mul_cancel hh)

theorem mult_sq (h z : ℕ) : mult h z ^ 2 = mult h z := by
  unfold mult
  split <;> simp

theorem divisible_pair (hn : 0 < n) {j : ℕ} (hh : h ∣ n) (hj : j ∣ n) :
    ∑ z : Fin n, mult h z * mult j z = (n : ℝ) / lcm h j := by
  rw [← divisible_sum hn (Nat.lcm_dvd hh hj)]
  refine sum_congr rfl fun z _ => ?_
  simp [mult, Nat.lcm_dvd_iff, ← ite_and, and_comm]

/-- A contribution with a common digit, before summing over words. -/
theorem equal_digit (hn : 0 < n) (x y : Cell) (dx : x.den ∣ n) (dy : y.den ∣ n)
    (cx : Nat.Coprime x.den x.modulus) (cy : Nat.Coprime y.den y.modulus)
    (a : ℕ) (ha : 0 < a) :
    (overlap (x.step a) (y.step a) : ℝ) =
      (a : ℝ) / n * ∑ z : Fin n,
        mult (gcd x.den a) z * mult (gcd y.den a) z * overlap x y := by
  have hx := Nat.pos_of_dvd_of_pos dx hn
  have hy := Nat.pos_of_dvd_of_pos dy hn
  rw [← sum_mul, divisible_pair hn ((Nat.gcd_dvd_left _ _).trans dx)
      ((Nat.gcd_dvd_left _ _).trans dy)]
  have e := common_ending x y hx hy cx cy [a] (by simpa)
  simp only [List.prod_cons, List.prod_nil, mul_one, Cell.run, List.foldl_cons, List.foldl_nil] at e
  have hh : 0 < lcm (gcd x.den a) (gcd y.den a) :=
    Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ hy)
  have er : (overlap (x.step a) (y.step a) : ℝ) * lcm (gcd x.den a) (gcd y.den a) =
      overlap x y * (a : ℝ) := by exact_mod_cast e
  field_simp
  linarith

abbrev Div (n : ℕ) := {r : ℕ // r ∈ n.divisors}

def stepFactor (a : ℕ) (r : Div n) : ℕ := gcd (n / r.val) a

theorem Div.dvd (r : Div n) : r.val ∣ n := (Nat.mem_divisors.mp r.property).1

theorem stepFactor_dvd (a : ℕ) (r : Div n) : stepFactor a r ∣ n :=
  (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd r.dvd)

def newIndex (a : ℕ) (r : Div n) : Div n :=
  ⟨r.val * stepFactor a r, Nat.mem_divisors.mpr
    ⟨(Nat.dvd_div_iff_mul_dvd r.dvd).mp (Nat.gcd_dvd_left _ _),
      (Nat.mem_divisors.mp r.property).2⟩⟩

def digitWeight (Y : ℕ → ℕ) (R a : ℕ) : ℝ :=
  if 0 < a ∧ a < R then ((Y a : ℝ) / (a * (R : ℝ))) ^ 2 * a else 0

theorem digitWeight_bounds (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a) (R a : ℕ) :
    0 ≤ digitWeight Y R a ∧ digitWeight Y R a ≤ (a : ℝ) / (R : ℝ)^2 ∧
    digitWeight Y R a ≤ 1 / (a : ℝ) := by
  unfold digitWeight
  split
  next h =>
    have ha : 0 < (a : ℝ) := by exact_mod_cast h.1
    have hr : (a : ℝ) < R := by exact_mod_cast h.2
    have hy : (Y a : ℝ) ≤ a := by exact_mod_cast hY a h.1
    have hr' := ha.trans hr
    have he : ((Y a : ℝ) / (a * (R : ℝ))) ^ 2 * a ≤ (a : ℝ) / (R : ℝ)^2 := by
      field_simp
      exact pow_le_pow_left₀ (by positivity) hy 2
    refine ⟨by positivity, he, he.trans ?_⟩
    field_simp
    exact pow_le_pow_left₀ ha.le hr.le 2
  next => exact ⟨le_rfl, by positivity, by positivity⟩

theorem digitWeight_half (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a) (R C : ℕ) :
    ∑ a : Fin C, digitWeight Y R a ≤ (1/2 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (digitWeight Y R)]
  rw [← sum_subset (s₁ := range C ∩ range R) (inter_subset_left) (fun a hc ha => by
    have h : ¬a < R := fun lt => ha (mem_inter.mpr ⟨hc, mem_range.mpr lt⟩)
    simp [digitWeight, h])]
  refine (sum_le_sum fun a _ => (digitWeight_bounds Y hY R a).2.1).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)).trans ?_
  by_cases hr : R = 0
  · simp [hr]
  have hp : 0 < R := Nat.pos_of_ne_zero hr
  have he : (∑ i ∈ range R, (i : ℝ)) * 2 = (R : ℝ) * (↑(R-1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ℝ)) (sum_range_id_mul_two R)
  have ht : (↑(R-1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
  simp only [div_eq_mul_inv, ← sum_mul]
  field_simp
  nlinarith

/-- A residue indicator for an allowed digit, or zero for a deleted one. -/
def accepted (keep : ℕ → Div n → Bool) (e : Fin C × Fin n) (r : Div n) : ℝ :=
  if keep e.1 r then mult (stepFactor e.1 r) e.2 else 0

def averageWeight (w : ℕ → ℝ) (e : Fin C × Fin n) : ℝ := w e.1 / n

theorem averageWeight_sum (hn : 0 < n) (w : ℕ → ℝ) :
    ∑ e : Fin C × Fin n, averageWeight w e = ∑ a : Fin C, w a := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [averageWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The conditional average bound at a single digit. -/
theorem average_test (hn : 0 < n) (C : ℕ)
    (keep : ℕ → Div n → Bool) (r : Div n) (v w : ℕ → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) :
    ∑ e : Fin C × Fin n, averageWeight w e * (v e.1 *
       (accepted keep e r ^ 2 * (newIndex e.1 r).val)) ≤
      ∑ e : Fin C × Fin n, averageWeight w e * (v e.1 * r.val) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  by_cases h : keep a r = true
  · simp only [averageWeight, accepted, h, ite_true, mult_sq, newIndex, Nat.cast_mul]
    rw [← mul_sum, ← mul_sum, ← sum_mul, divisible_sum hn (stepFactor_dvd ↑a r),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp := Nat.pos_of_dvd_of_pos (stepFactor_dvd ↑a r) hn
    apply le_of_eq
    field_simp
  · refine sum_le_sum fun z _ => ?_
    have he : accepted keep (a,z) r = 0 := ite_eq_right h
    rw [he]
    simp only [pow_two, zero_mul, mul_zero]
    unfold averageWeight
    exact mul_nonneg (div_nonneg (hw _) (Nat.cast_nonneg _)) (mul_nonneg (hv _) (Nat.cast_nonneg _))

/-- Finite harmonic sum with the term at zero set to zero. -/
def harmonic (C : ℕ) : ℝ := ∑ a : Fin C, 1 / (a.val : ℝ)

/-- All the last-step hypotheses specialized to actual digits. The bins are
specified by their left-end map Y and any fixed digit tests are allowed. -/
def digitEnding (hn : 0 < n) (C : ℕ) (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (keep : ℕ → Div n → Bool) : Ending (Div n) ℕ (Fin C × Fin n) where
  index r := r.val
  pos r := Nat.pos_of_dvd_of_pos r.dvd hn
  prev e := Y e.1
  step e := newIndex e.1
  mask := accepted keep
  weight R := averageWeight (digitWeight Y R)
  major := averageWeight (fun a => 1/(a : ℝ))
  H := 1 + harmonic C
  H_one := le_add_of_nonneg_right (sum_nonneg fun a _ => by positivity)
  grows e r := Nat.dvd_mul_right _ _
  weight_pos R e :=
    div_nonneg (digitWeight_bounds Y hY R e.1).1 (by positivity)
  major_pos e := by unfold averageWeight; positivity
  weight_le R e :=
    div_le_div_of_nonneg_right (digitWeight_bounds Y hY R e.1).2.2 (by positivity)
  half R := by
    rw [averageWeight_sum hn]
    exact digitWeight_half Y hY R C
  outer := by
    rw [averageWeight_sum hn]
    exact le_add_of_nonneg_left (by norm_num)
  test w hw r v hv := by
    rcases hw with rfl | ⟨R,rfl⟩
    · exact average_test hn C keep r (fun a => v (Y a)) (fun a => 1/(a : ℝ))
        (fun _ => hv _) (fun _ => by positivity)
    · exact average_test hn C keep r (fun a => v (Y a)) (digitWeight Y R)
        (fun _ => hv _) (fun a => (digitWeight_bounds Y hY R a).1)

/-- No factor depending on the number of divisors is needed. The sum
is over divisors t of n/r, each weighted by exactly 1/t. -/
theorem digitEnding_cost (hn : 0 < n) (C : ℕ) (Y : ℕ → ℕ)
    (hY : ∀ a, 0 < a → Y a ≤ a) (keep : ℕ → Div n → Bool) (r : Div n) :
    (digitEnding hn C Y hY keep).cost r =
      ∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ) := by
  have hr := Nat.pos_of_dvd_of_pos r.dvd hn
  have hd : 0 < n/r.val := Nat.div_pos (Nat.le_of_dvd hn r.dvd) hr
  change (∑ s : Div n with r.val ∣ s.val, (r.val : ℝ) / s.val) = _
  refine sum_bij (fun s _ => s.val / r.val) ?_ ?_ ?_ ?_
  · intro s hs
    have he := (mem_filter.mp hs).2
    refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd r.dvd).mpr ?_, hd.ne'⟩
    rw [Nat.mul_div_cancel' he]
    exact s.dvd
  · intro s hs t ht hst
    apply Subtype.ext
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hs).2,
      Nat.mul_div_cancel' (mem_filter.mp ht).2] using congrArg (r.val * ·) hst
  · intro t ht
    have hrt := (Nat.dvd_div_iff_mul_dvd r.dvd).mp (Nat.mem_divisors.mp ht).1
    refine ⟨⟨r.val*t, Nat.mem_divisors.mpr ⟨hrt, hn.ne'⟩⟩,
      mem_filter.mpr ⟨mem_univ _, Nat.dvd_mul_right _ _⟩, ?_⟩
    exact Nat.mul_div_cancel_left t hr
  · intro s hs
    have hp := Nat.pos_of_dvd_of_pos s.dvd hn
    have he := (mem_filter.mp hs).2
    have ht : 0 < s.val/r.val := Nat.div_pos (Nat.le_of_dvd hp he) hr
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.mul_div_cancel' he

/-- Estimate (4.15), conditional on the real nonnegative one-step norm
inequalities. Index zero corresponds to stage three. No bound on the number
of divisors and no common choice of maximizing cutoff is assumed. -/
theorem ordered_tail (hn : 0 < n) (C : ℕ) (Y : ℕ → ℕ)
    (hY : ∀ a, 0 < a → Y a ≤ a) (keep : ℕ → Div n → Bool)
    (F : ℕ → ℕ → (Div n → ℝ) → ℝ) (v : ℕ → Div n → ℝ) (J : ℕ)
    (hF : ∀ j R c, 0 ≤ F j R c) (hv : ∀ j r, 0 ≤ v j r)
    (hb : ∀ R c, F 0 R c ≤ ∑ r, v 0 r * |c r|)
    (hi : ∀ j < J, ∀ R c, F (j+1) R c ≤
      (∑ r, v (j+1) r * |c r|) +
       rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
         F j (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r))))
    (R : Div n → ℕ) :
    ∑ t, F J (R t) (Ending.atom t) ≤
      ∑ k ∈ range (J+1), ∑ r : Div n, v (J-k) r *
        (√(∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ)) *
          √(2*(1+harmonic C) * (1/2 : ℝ)^k)) := by
  have h := (digitEnding hn C Y hY keep).sum_ending F v J hF hv hb hi R
  simp only [digitEnding_cost] at h
  exact h

end
end PierceResidues
