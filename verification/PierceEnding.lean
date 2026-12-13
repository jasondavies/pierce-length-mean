module

public import PierceSampling
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
An abstract version of the common-ending estimate in Section 4.

The coefficient for a last digit a and residue Z is pulled back along
r ↦ r*h and multiplied by the test that h divides Z. The factor r*h
in the energy sum cancels its probability. The supremum in the right
cutoff is majorized only on the outermost step of the whole ending.
-/

@[expose] public section

namespace PierceResidues

open Finset

noncomputable section

variable {ι κ ε : Type*} [Fintype ι] [Fintype ε]

/-- Weighted Euclidean norm over finite last-step choices. -/
def rms (w f : ε → ℝ) : ℝ := √(∑ e, w e * f e ^ 2)

theorem rms_mono {w f g : ε → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hf : ∀ e, 0 ≤ f e) (h : ∀ e, f e ≤ g e) :
    rms w f ≤ rms w g := by
  apply Real.sqrt_le_sqrt
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hf e) (h e) 2) (hw e)

theorem rms_mul (w f : ε → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    rms w (fun e => b * f e) = b * rms w f := by
  unfold rms
  simp only [mul_pow, mul_left_comm _ (b ^ 2), ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

theorem rms_add {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e) (f g : ε → ℝ) :
    rms w (fun e => f e + g e) ≤ rms w f + rms w g := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun e => √(w e) * f e) (fun e => √(w e) * g e)
  have h (e : ε) : √(w e) * f e * (√(w e) * g e) = w e * (f e * g e) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw e)]
  simp only [h, mul_pow, Real.sq_sqrt (hw _)] at cs
  have hs (a : ε → ℝ) : 0 ≤ ∑ e, w e * a e ^ 2 :=
    sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)
  unfold rms
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have he (e : ε) : w e * (f e + g e)^2 =
      w e * f e^2 + w e * g e^2 + 2 * (w e * (f e * g e)) := by ring
  rw [add_sq]
  simp only [he, sum_add_distrib, ← mul_sum, Real.sq_sqrt (hs f), Real.sq_sqrt (hs g)]
  linarith

theorem rms_sum {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e)
    {α : Type*} (s : Finset α) (f : α → ε → ℝ) :
    rms w (fun e => ∑ a ∈ s, f a e) ≤ ∑ a ∈ s, rms w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rms]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (rms_add hw _ _).trans (add_le_add_right ih _)

/-- The finite last-step data. In the paper the state index is the removed
factor, the choice is (a,Z), and the next cutoff is the left end of a's bin.
The last two hypotheses are one-step energy bounds, one uniform in R. -/
structure Ending (ι κ ε : Type*) [Fintype ε] where
  index : ι → ℕ
  pos : ∀ r, 0 < index r
  prev : ε → κ
  step : ε → ι → ι
  mask : ε → ι → ℝ
  weight : κ → ε → ℝ
  major : ε → ℝ
  H : ℝ
  H_one : 1 ≤ H
  grows : ∀ e r, index r ∣ index (step e r)
  weight_pos : ∀ R e, 0 ≤ weight R e
  major_pos : ∀ e, 0 ≤ major e
  weight_le : ∀ R e, weight R e ≤ major e
  half : ∀ R, ∑ e, weight R e ≤ (1/2 : ℝ)
  outer : ∑ e, major e ≤ H
  test : ∀ (w : ε → ℝ), (w = major ∨ ∃ R, w = weight R) →
    ∀ s (v : κ → ℝ), (∀ Y, 0 ≤ v Y) →
      ∑ e, w e * (v (prev e) * (mask e s ^ 2 * index (step e s))) ≤
        ∑ e, w e * (v (prev e) * index s)

namespace Ending

variable (p : Ending ι κ ε) [DecidableEq ι]

def restrict (e : ε) (c : ι → ℝ) (s : ι) : ℝ := p.mask e s * c (p.step e s)

/-- Push the squared coefficients of an ending through one additional digit. -/
def push (w : ε → ℝ) (M : κ → ι → ℝ) (t : ι) : ℝ :=
  ∑ e, w e * ∑ s, if p.step e s = t then M (p.prev e) s * p.mask e s ^ 2 else 0

def mass (r : ι) : ℕ → κ → ι → ℝ
  | 0, _, t => if t = r then 1 else 0
  | k+1, R, t => p.push (p.weight R) (mass r k) t

def cap (r : ι) : ℕ → ι → ℝ
  | 0, t => if t = r then 1 else 0
  | k+1, t => p.push p.major (p.mass r k) t

theorem push_pos {w : ε → ℝ} {M : κ → ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hM : ∀ R s, 0 ≤ M R s) (t : ι) :
    0 ≤ p.push w M t := by
  apply sum_nonneg
  intro e _
  refine mul_nonneg (hw e) (sum_nonneg fun s _ => ?_)
  split
  · exact mul_nonneg (hM _ _) (sq_nonneg _)
  · exact le_rfl

theorem mass_pos (r : ι) (k : ℕ) (R : κ) (t : ι) : 0 ≤ p.mass r k R t := by
  induction k generalizing R t with
  | zero => simp only [mass]; split <;> norm_num
  | succ k ih => exact p.push_pos (p.weight_pos R) ih t

theorem cap_pos (r : ι) (k : ℕ) (t : ι) : 0 ≤ p.cap r k t := by
  cases k with
  | zero => simp only [cap]; split <;> norm_num
  | succ k => exact p.push_pos p.major_pos (p.mass_pos r k) t

theorem mass_le (r : ι) (k : ℕ) (R : κ) (t : ι) :
    p.mass r k R t ≤ p.cap r k t := by
  cases k with
  | zero => simp [mass, cap]
  | succ k =>
    apply sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_right (p.weight_le R e) (sum_nonneg fun s _ => ?_)
    split
    · exact mul_nonneg (p.mass_pos _ _ _ _) (sq_nonneg _)
    · exact le_rfl

theorem push_weighted (w : ε → ℝ) (M : κ → ι → ℝ) (f : ι → ℝ) :
    ∑ t, p.push w M t * f t =
      ∑ e, w e * ∑ s, M (p.prev e) s * (p.mask e s ^ 2 * f (p.step e s)) := by
  simp only [push, sum_mul, mul_assoc, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, sum_comm]
  simp

theorem mass_support (r t : ι) (hnt : ¬p.index r ∣ p.index t) (k : ℕ) (R : κ) :
    p.mass r k R t = 0 := by
  induction k generalizing t R with
  | zero =>
    have hne : t ≠ r := by rintro rfl; exact hnt dvd_rfl
    simp [mass, hne]
  | succ k ih =>
    rw [mass, push]
    refine sum_eq_zero fun e _ => mul_eq_zero_of_right _ (sum_eq_zero fun s _ => ?_)
    split
    next h => exact mul_eq_zero_of_left (ih _ (fun he => hnt (h ▸ he.trans (p.grows e s))) _) _
    next => rfl

theorem cap_support (r t : ι) (hnt : ¬p.index r ∣ p.index t) (k : ℕ) :
    p.cap r k t = 0 := by
  cases k with
  | zero =>
    have hne : t ≠ r := by rintro rfl; exact hnt dvd_rfl
    simp [cap, hne]
  | succ k =>
    rw [cap, push]
    refine sum_eq_zero fun e _ => mul_eq_zero_of_right _ (sum_eq_zero fun s _ => ?_)
    split
    next h =>
      exact mul_eq_zero_of_left (p.mass_support r s
        (fun he => hnt (h ▸ he.trans (p.grows e s))) k _) _
    next => rfl

theorem push_total {M : κ → ι → ℝ} {w : ε → ℝ} {b : ℝ}
    (hM : ∀ R s, 0 ≤ M R s) (h : ∀ R, ∑ t, M R t * p.index t ≤ b)
    (hw : w = p.major ∨ ∃ R, w = p.weight R) (hw' : ∀ e, 0 ≤ w e) :
    ∑ t, p.push w M t * p.index t ≤ (∑ e, w e) * b := by
  rw [p.push_weighted]
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun s _ => p.test w hw s (fun R => M R s) (fun R => hM R s)).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (hw' _)

theorem mass_total (r : ι) (k : ℕ) (R : κ) :
    ∑ t, p.mass r k R t * p.index t ≤ (1/2 : ℝ)^k * p.index r := by
  induction k generalizing R with
  | zero => simp [mass]
  | succ k ih =>
    change ∑ t, p.push (p.weight R) (p.mass r k) t * p.index t ≤ _
    refine (p.push_total (p.mass_pos r k) ih (.inr ⟨R, rfl⟩) (p.weight_pos R)).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.half R) (by positivity)

theorem cap_total (r : ι) (k : ℕ) :
    ∑ t, p.cap r k t * p.index t ≤ (2*p.H * (1/2 : ℝ)^k) * p.index r := by
  cases k with
  | zero =>
    simp only [cap, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      pow_zero, mul_one]
    exact le_mul_of_one_le_left (by positivity) (by linarith [p.H_one])
  | succ k =>
    change ∑ t, p.push p.major (p.mass r k) t * p.index t ≤ _
    refine (p.push_total (p.mass_pos r k) (p.mass_total r k) (.inl rfl) p.major_pos).trans ?_
    refine (mul_le_mul_of_nonneg_right p.outer (show 0 ≤ (1/2 : ℝ)^k * p.index r
      by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- Norm multiplier for an arbitrary coefficient after exactly k steps. -/
def radius (r : ι) (k : ℕ) (R : κ) (c : ι → ℝ) : ℝ :=
  √(∑ t, p.mass r k R t * c t ^ 2)

theorem radius_zero (r : ι) (R : κ) (c : ι → ℝ) :
    p.radius r 0 R c = |c r| := by
  simp [radius, mass, ite_mul, Real.sqrt_sq_eq_abs]

theorem radius_succ (r : ι) (k : ℕ) (R : κ) (c : ι → ℝ) :
    p.radius r (k+1) R c =
      rms (p.weight R) (fun e => p.radius r k (p.prev e) (p.restrict e c)) := by
  unfold radius rms
  simp only [mass]
  rw [p.push_weighted]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [Real.sq_sqrt (sum_nonneg fun s _ =>
    mul_nonneg (p.mass_pos r k (p.prev e) s) (sq_nonneg _))]
  simp only [restrict, mul_pow]

/-- Iteration assuming the one-step bound, at arbitrary coefficients. Here
j = 0 denotes the initial stage of the recursion (j = 3 in the paper). -/
theorem iteration (F : ℕ → κ → (ι → ℝ) → ℝ) (v : ℕ → ι → ℝ) (J : ℕ)
    (hn : ∀ j R c, 0 ≤ F j R c) (hv : ∀ j r, 0 ≤ v j r)
    (hb : ∀ R c, F 0 R c ≤ ∑ r, v 0 r * |c r|)
    (hi : ∀ j < J, ∀ R c, F (j+1) R c ≤
      (∑ r, v (j+1) r * |c r|) +
       rms (p.weight R) (fun e => F j (p.prev e) (p.restrict e c)))
    (j : ℕ) (hj : j ≤ J) (R : κ) (c : ι → ℝ) :
    F j R c ≤ ∑ k ∈ range (j+1), ∑ r, v (j-k) r * p.radius r k R c := by
  induction j generalizing R c with
  | zero => simpa [p.radius_zero] using hb R c
  | succ j ih =>
    refine (hi j hj R c).trans ?_
    rw [sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, p.radius_zero]
    refine add_le_add ?_ le_rfl
    refine (rms_mono (p.weight_pos R) (fun e => hn _ _ _)
      (fun e => ih (by omega) (p.prev e) (p.restrict e c))).trans ?_
    refine (rms_sum (p.weight_pos R) (range (j+1)) (fun k e =>
      ∑ r, v (j-k) r * p.radius r k (p.prev e) (p.restrict e c))).trans ?_
    refine sum_le_sum fun k _ => ?_
    refine (rms_sum (p.weight_pos R) univ (fun r e =>
      v (j-k) r * p.radius r k (p.prev e) (p.restrict e c))).trans ?_
    refine sum_le_sum fun r _ => le_of_eq ?_
    rw [rms_mul _ _ (hv (j-k) r), p.radius_succ]

def atom (t s : ι) : ℝ := if s = t then 1 else 0

theorem radius_atom (r t : ι) (k : ℕ) (R : κ) :
    p.radius r k R (atom t) ≤ √(p.cap r k t) := by
  apply Real.sqrt_le_sqrt
  simpa [atom, ite_pow, mul_ite] using p.mass_le r k R t

/-- A harmonic sum over the multiples of a state. -/
def cost (r : ι) : ℝ :=
  ∑ t ∈ univ.filter (fun t => p.index r ∣ p.index t),
    (p.index r : ℝ) / p.index t

theorem cap_bound (r : ι) (k : ℕ) :
    ∑ t, √(p.cap r k t) ≤ √(p.cost r) * √(2*p.H * (1/2 : ℝ)^k) := by
  let S := univ.filter (fun t => p.index r ∣ p.index t)
  let f (t : ι) : ℝ := p.index r / (p.index t : ℝ)
  let g (t : ι) : ℝ := p.cap r k t * p.index t / (p.index r : ℝ)
  have hf (t : ι) : 0 ≤ f t := by unfold f; positivity
  have hg (t : ι) : 0 ≤ g t :=
    div_nonneg (mul_nonneg (p.cap_pos r k t) (by positivity)) (by positivity)
  have ht (t : ι) : 0 < (p.index t : ℝ) := by exact_mod_cast p.pos t
  have he (t : ι) : √(p.cap r k t) = √(f t) * √(g t) := by
    rw [← Real.sqrt_mul (hf t)]
    congr 1
    unfold f g
    have hi := ht r
    have hj := ht t
    field_simp
  have hs : ∑ t ∈ S, g t ≤ 2*p.H * (1/2 : ℝ)^k := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun t _ _ => hg t)).trans
    simp only [g, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (ht r)).mpr (p.cap_total r k)
  rw [← sum_subset (subset_univ S) (fun t _ hn => by
    have hnd : ¬p.index r ∣ p.index t := by simpa [S] using hn
    rw [p.cap_support r t hnd k, Real.sqrt_zero])]
  simp_rw [he]
  exact (Real.sum_sqrt_mul_sqrt_le S hf hg).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))

/-- Only one harmonic factor is paid for the whole ending. Each output
may be evaluated at its own cutoff, including a maximizing one. -/
theorem sum_ending (F : ℕ → κ → (ι → ℝ) → ℝ) (v : ℕ → ι → ℝ) (J : ℕ)
    (hn : ∀ j R c, 0 ≤ F j R c) (hv : ∀ j r, 0 ≤ v j r)
    (hb : ∀ R c, F 0 R c ≤ ∑ r, v 0 r * |c r|)
    (hi : ∀ j < J, ∀ R c, F (j+1) R c ≤
      (∑ r, v (j+1) r * |c r|) +
       rms (p.weight R) (fun e => F j (p.prev e) (p.restrict e c)))
    (R : ι → κ) :
    ∑ t, F J (R t) (atom t) ≤
      ∑ k ∈ range (J+1), ∑ r, v (J-k) r *
          (√(p.cost r) * √(2*p.H * (1/2 : ℝ)^k)) := by
  refine (sum_le_sum fun t _ => p.iteration F v J hn hv hb hi J le_rfl (R t) (atom t)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hv _ _)
  exact (sum_le_sum fun t _ => p.radius_atom r t k (R t)).trans (p.cap_bound r k)

end Ending
end
end PierceResidues
