module

public import PierceLow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-!
# A refined majorant for the ideal low-conductor step

This gives the two finite bounds stated immediately after (4.8).
The two-step case uses the input squared norm. All later steps use a
bound on single input coefficients.
-/

@[expose] public section

namespace PierceResidues.Refined

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def B (d : ℕ) := ∏ p ∈ d.primeFactors, (1 + 4 / √(p:ℝ))

def halfWeight : ArithmeticFunction ℝ :=
  ⟨fun d => |(μ d : ℝ)| / √(d:ℝ), by simp⟩

theorem half_apply (d : ℕ) : halfWeight d = |(μ d : ℝ)| / √(d:ℝ) := rfl

theorem half_mult : IsMultiplicative halfWeight := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [half_apply], ?_⟩
  intro a b _ _ h
  simp only [half_apply, isMultiplicative_moebius.map_mul_of_coprime h,
    Int.cast_mul, abs_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_mul_div_comm]

theorem half_sum_pp {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ (p^k).divisors, halfWeight d = 1 + 1 / √(p:ℝ) := by
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', add_comm]
  have h0 : halfWeight (p^0) = 1 := by simp [half_apply]
  rw [h0, sum_eq_single 0]
  · simp [half_apply, moebius_apply_prime hp]
  · intro i _ hi
    simp [half_apply, moebius_apply_prime_pow hp (Nat.succ_ne_zero _), hi]
  · exact fun h => False.elim (h (mem_range.mpr hk))

theorem B_nonneg (d : ℕ) : 0 ≤ B d :=
  prod_nonneg fun p _ => by positivity

theorem B_mul {a b : ℕ} (h : a.Coprime b) : B (a*b) = B a * B b := by
  rw [B, B, B, h.primeFactors_mul, prod_union h.disjoint_primeFactors]

/-- The two absolute Möbius sums for the different starting norms. -/
theorem majorants (d : ℕ) (hd : 0 < d) :
    (∑ m ∈ d.divisors, halfWeight m) ≤ B d ∧ (∑ m ∈ d.divisors, localWeight m) ≤ B d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [B, local_apply, half_apply, tau]
  | prime_pow p k hp hk =>
    rw [half_sum_pp hp hk, local_sum_pp hp hk, B, Nat.primeFactors_prime_pow hk.ne' hp,
      prod_singleton]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hs : √(p:ℝ) ≤ p := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact ⟨by gcongr; norm_num,
      add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs) _⟩
  | coprime a b ha hb h ia ib =>
    have he : ∑ m ∈ (a*b).divisors, halfWeight m =
        (∑ m ∈ a.divisors, halfWeight m) * ∑ m ∈ b.divisors, halfWeight m := by
      rw [← coe_mul_zeta_apply, ← coe_mul_zeta_apply, ← coe_mul_zeta_apply,
        (half_mult.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h]
    rw [he, local_sum_mul h, B_mul h]
    have hA := ia (by omega)
    have hB := ib (by omega)
    exact ⟨mul_le_mul hA.1 hB.1 (sum_nonneg fun m _ => by rw [half_apply]; positivity)
      (B_nonneg _), mul_le_mul hA.2 hB.2 (sum_nonneg fun m _ => weight_nonneg m) (B_nonneg _)⟩

/-- All input coordinates contributing at one conductor. -/
def coords (d : ℕ) := d.divisors.sigma (fun m => unitsBelow m)

theorem coords_size (d : ℕ) : (coords d).card = d := by
  have he (m : ℕ) : (unitsBelow m).card = m.totient := by
    simp only [unitsBelow, Nat.totient_eq_card_coprime, Nat.coprime_comm (n := m)]
  simp only [coords, card_sigma, he, Nat.sum_totient]

/-- First amplitude using the input squared norm. -/
theorem first_norm (u f : ℕ → ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (d : ℕ) (hd : 0 < d)
    (hf : (∑ m ∈ d.divisors, ∑ y ∈ unitsBelow m, ‖f m y‖^2) ≤ b^2) :
    ‖amplitude u f d‖ ≤ b / √(d:ℝ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hq : 0 < √(d:ℝ) := by positivity
  have he : (∑ m ∈ d.divisors, ∑ y ∈ unitsBelow m, ‖f m y‖)^2 ≤ (d:ℝ)*b^2 := by
    have ht := sum_mul_sq_le_sq_mul_sq (coords d) (fun _ => (1:ℝ)) (fun i => ‖f i.1 i.2‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, coords_size] at ht
    simp only [coords, sum_sigma] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hf hp.le)
  rw [amplitude, norm_div, Complex.norm_natCast]
  have hterm (m : ℕ) (_ : m ∈ d.divisors) :
      ‖u d m * ∑ y ∈ unitsBelow m, f m y‖ ≤ ∑ y ∈ unitsBelow m, ‖f m y‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu d m)).trans (norm_sum_le _ _)
  have ht : ‖∑ m ∈ d.divisors, u d m * ∑ y ∈ unitsBelow m, f m y‖ ≤ √(d:ℝ)*b := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hp.le]
  refine (div_le_div_of_nonneg_right ht hp.le).trans (le_of_eq ?_)
  rw [div_eq_div_iff hp.ne' hq.ne', mul_right_comm, Real.mul_self_sqrt hp.le, mul_comm]

/-- Second ideal step. The local energy hypothesis follows by restricting
the global squared norm to the contributing inputs for each d. -/
theorem refined_two (u v f : ℕ → ℕ → ℂ)
    (hu : ∀ d m, ‖u d m‖ ≤ 1) (hv : ∀ d m, ‖v d m‖ ≤ 1)
    {b σ : ℝ} (hb : 0 ≤ b) (hs : 3/4 ≤ σ)
    (d : ℕ) (hd : 0 < d)
    (hf : ∀ m ∈ d.divisors, (∑ n ∈ m.divisors, ∑ y ∈ unitsBelow n, ‖f n y‖^2) ≤ b^2) :
    ‖lowStep v (amplitude u f) d‖ ≤ 3 * σ^2 * B d / d * b := by
  refine (lowStep_le v _ hv d).trans ?_
  have he (m : ℕ) (hm : m ∈ d.divisors) :
      |(μ m : ℝ)| * ‖amplitude u f m‖ ≤ halfWeight m * b := by
    refine (mul_le_mul_of_nonneg_left
      (first_norm u f hu hb m (Nat.pos_of_mem_divisors hm) (hf m hm)) (abs_nonneg _)).trans
      (le_of_eq ?_)
    rw [half_apply]
    ring
  refine (div_le_div_of_nonneg_right (sum_le_sum he) (Nat.cast_nonneg d)).trans ?_
  rw [← sum_mul, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb) (Nat.cast_nonneg d)
  exact (majorants d hd).1.trans (le_mul_of_one_le_left (B_nonneg d) (by nlinarith))

/-- Steps i ≥ 3 with the input bounded coordinatewise. The amplitude
q k is indexed after k+1 steps, so the left side is step k+3. -/
theorem refined_later (z : ℕ → ℂ) (hz : ∀ d, 0 < d → IsPrimitiveRoot (z d) d)
    (u : ℕ → ℕ → ℕ → ℂ) (hu : ∀ j d m, ‖u j d m‖ ≤ 1)
    (f : ℕ → ℕ → ℂ) (q : ℕ → ℕ → ℂ)
    (h0 : q 0 = amplitude (u 0) f)
    (hr : ∀ k, q (k+1) = amplitude (u (k+1)) (phased z (q k)))
    {b σ : ℝ} (hb : 0 ≤ b) (hs : 3/4 ≤ σ) (hm : σ = 1 ∨ f 1 0 = 0)
    (hf : ∀ d, 0 < d → ∀ x ∈ unitsBelow d, ‖f d x‖ ≤ b)
    (k d : ℕ) (hd : 0 < d) :
    ‖q (k+2) d‖ ≤ 3 * σ^(k+3) * B d / d * b := by
  have hp : 0 < σ := by linarith
  rw [hr (k+1), amplitude_phased _ _ _ hz]
  refine (lowStep_le _ _ (hu _) d).trans ?_
  have he (m : ℕ) (h : m ∈ d.divisors) :
      |(μ m : ℝ)| * ‖q (k+1) m‖ ≤ 2 * σ^(k+2) * localWeight m * b := by
    refine (mul_le_mul_of_nonneg_left
      (ideal_contraction z hz u hu f q h0 hr hb hs hm hf k m (Nat.pos_of_mem_divisors h))
      (abs_nonneg _)).trans (le_of_eq ?_)
    rw [local_apply]
    ring
  refine (div_le_div_of_nonneg_right (sum_le_sum he) (Nat.cast_nonneg d)).trans ?_
  rw [← sum_mul, ← mul_sum, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb) (Nat.cast_nonneg d)
  refine mul_le_mul ?_ (majorants d hd).2 (sum_nonneg fun i _ => weight_nonneg i) (by positivity)
  rw [pow_succ σ (k+2), mul_left_comm 3, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Both bounds in the normalization of the paper. -/
theorem refined_ideal (z : ℕ → ℂ) (hz : ∀ d, 0 < d → IsPrimitiveRoot (z d) d)
    (u : ℕ → ℕ → ℕ → ℂ) (hu : ∀ j d m, ‖u j d m‖ ≤ 1)
    (f : ℕ → ℕ → ℂ) (q : ℕ → ℕ → ℂ)
    (h0 : q 0 = amplitude (u 0) f)
    (hr : ∀ k, q (k+1) = amplitude (u (k+1)) (phased z (q k)))
    {b M σ : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hs : 3/4 ≤ σ) (hm : σ = 1 ∨ f 1 0 = 0)
    (hf : ∀ d, 0 < d → ∀ x ∈ unitsBelow d, ‖f d x‖ ≤ b)
    (hE : ∀ m : ℕ, (∑ n ∈ m.divisors, ∑ y ∈ unitsBelow n, ‖f n y‖^2) ≤ M^2)
    (k d : ℕ) (hd : 0 < d) :
    ‖q (k+1) d‖ ≤ 3 * σ^(k+2) * B d / d * (if k = 0 then M else b) := by
  cases k with
  | zero =>
    rw [hr 0, amplitude_phased _ _ _ hz, h0, ite_eq_left rfl]
    exact refined_two _ _ f (hu 0) (hu 1) hM hs d hd (fun m _ => hE m)
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact refined_later z hz u hu f q h0 hr hb hs hm hf k d hd

end
end PierceResidues.Refined
