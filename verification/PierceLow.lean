module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
Finite divisor estimate for the ideal small-conductor operators.
-/

@[expose] public section

namespace PierceResidues

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

def localWeight : ArithmeticFunction ℝ :=
  ⟨fun n => |(μ n : ℝ)| * tau n ^ 2 / n, by simp⟩

theorem local_apply (n : ℕ) : localWeight n = |(μ n : ℝ)| * tau n ^ 2 / n := rfl

theorem local_mult : IsMultiplicative localWeight := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [local_apply, tau], ?_⟩
  intro a b _ _ h
  simp only [local_apply, tau, h.card_divisors_mul,
    isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul, Nat.cast_mul, abs_mul,
    mul_pow, div_mul_div_comm]
  ring

theorem local_sum_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a*b).divisors, localWeight d =
      (∑ d ∈ a.divisors, localWeight d) * ∑ d ∈ b.divisors, localWeight d := by
  rw [← coe_mul_zeta_apply, ← coe_mul_zeta_apply, ← coe_mul_zeta_apply,
    (local_mult.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h]

theorem local_sum_pp {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ (p^k).divisors, localWeight d = 1 + 4 / (p : ℝ) := by
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', add_comm]
  have h0 : localWeight (p^0) = 1 := by simp [local_apply, tau]
  rw [h0, sum_eq_single 0]
  · have he : tau p = 2 := by
      have ht := sigma_zero_apply_prime_pow (i := 1) hp
      rw [pow_one, sigma_zero_apply] at ht
      unfold tau
      norm_cast
    simp [local_apply, he, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro i _ hi
    simp [local_apply, moebius_apply_prime_pow hp (Nat.succ_ne_zero _), hi]
  · exact fun h => False.elim (h (mem_range.mpr hk))

theorem weight_nonneg (n : ℕ) : 0 ≤ localWeight n := by rw [local_apply]; positivity

/-- The absolute divisor majorant contracts even at conductor 2. -/
theorem local_sum_bound (d : ℕ) (hd : 1 < d) :
    ∑ m ∈ d.divisors, localWeight m ≤ 3/4 * tau d ^ 2 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p k hp hk =>
    rw [local_sum_pp hp hk]
    have h1 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h2 : (2 : ℝ) ≤ tau (p ^ k) := by
      unfold tau
      rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
      exact_mod_cast show 2 ≤ k+1 by omega
    have h3 : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  | coprime a b ha hb h ia ib =>
    have e : tau (a*b) = tau a * tau b := by simp [tau, h.card_divisors_mul]
    rw [local_sum_mul h, e, mul_pow]
    refine (mul_le_mul (ia ha) (ib hb) (sum_nonneg fun d _ => weight_nonneg d)
      (by positivity)).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (tau a)) (sq_nonneg (tau b))]

/-- A normalized divisor update. The multiplier may depend on both conductors. -/
def lowStep (u : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ m ∈ d.divisors, u d m * ((μ m : ℂ) * q m)) / (d : ℂ)

theorem lowStep_le (u : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1) (d : ℕ) :
    ‖lowStep u q d‖ ≤ (∑ m ∈ d.divisors, |(μ m : ℝ)| * ‖q m‖) / d := by
  rw [lowStep, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun m _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hu d m)).trans ?_
  exact le_of_eq (by rw [norm_mul, Complex.norm_intCast])

theorem tau_ge_one {d : ℕ} (hd : 0 < d) : 1 ≤ tau d := by
  unfold tau
  exact_mod_cast card_pos.mpr ⟨d, Nat.mem_divisors_self d hd.ne'⟩

theorem lowStep_first (u : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1)
    {b : ℝ} (hq : ∀ d, 0 < d → ‖q d‖ ≤ b) (d : ℕ) :
    ‖lowStep u q d‖ ≤ b * tau d / d := by
  refine (lowStep_le u q hu d).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs (m : ℕ) (hm : m ∈ d.divisors) : |(μ m : ℝ)| * ‖q m‖ ≤ b := by
    have hmo : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := m)
    exact (mul_le_of_le_one_left (norm_nonneg _) hmo).trans (hq m (Nat.pos_of_mem_divisors hm))
  simpa [tau, mul_comm] using sum_le_sum hs

theorem lowStep_gain (u : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hq : ∀ d, 0 < d → ‖q d‖ ≤ b * tau d ^ 2 / d)
    (d : ℕ) (hd : 1 < d) :
    ‖lowStep u q d‖ ≤ (3/4*b) * tau d ^ 2 / d := by
  refine (lowStep_le u q hu d).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs (m : ℕ) (hm : m ∈ d.divisors) :
      |(μ m : ℝ)| * ‖q m‖ ≤ b * localWeight m := by
    refine (mul_le_mul_of_nonneg_left (hq m (Nat.pos_of_mem_divisors hm))
      (abs_nonneg _)).trans (le_of_eq ?_)
    rw [local_apply]
    ring
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (local_sum_bound d hd) hb).trans (le_of_eq (by ring))

theorem lowStep_one (u : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1) :
    ‖lowStep u q 1‖ ≤ ‖q 1‖ := by
  simpa using lowStep_le u q hu 1

/-- Bound for any sequence of normalized ideal updates. Input q 0 is the
amplitude after the first ideal step in the paper. -/
theorem low_envelope (q : ℕ → ℕ → ℂ) (u : ℕ → ℕ → ℕ → ℂ) (hu : ∀ k d m, ‖u k d m‖ ≤ 1)
    (hr : ∀ k, q (k+1) = lowStep (u k) (q k))
    {b σ : ℝ} (hb : 0 ≤ b) (hσ : 3/4 ≤ σ) (hm : σ = 1 ∨ q 0 1 = 0)
    (hq : ∀ d, 0 < d → ‖q 0 d‖ ≤ b) (k d : ℕ) (hd : 0 < d) :
    ‖q (k+1) d‖ ≤ b * σ^k * tau d ^ 2 / d := by
  have hp : 0 ≤ σ := by linarith
  induction k generalizing d with
  | zero =>
    rw [hr, pow_zero, mul_one]
    refine (lowStep_first _ _ (hu 0) hq d).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [tau_ge_one hd]) hb) (by positivity)
  | succ k ih =>
    rw [hr]
    by_cases h : d = 1
    · subst d
      apply (lowStep_one _ _ (hu (k+1))).trans
      rcases hm with hσ' | hm
      · simpa only [hσ', one_pow] using ih 1 (by decide)
      · have hmass (i : ℕ) : ‖q i 1‖ ≤ 0 := by
          induction i with
          | zero => simp [hm]
          | succ j ih' => rw [hr]; exact (lowStep_one _ _ (hu j)).trans ih'
        exact (hmass _).trans (by positivity)
    · have hgt : 1 < d := by omega
      refine (lowStep_gain _ _ (hu (k+1)) (by positivity) ih d hgt).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [pow_succ, ← mul_assoc b]
      exact (mul_le_mul_of_nonneg_right hσ (by positivity)).trans (le_of_eq (by ring))

/-- Divisor expansion of the indicator of a unit. -/
theorem unit_expansion {d : ℕ} (hd : 0 < d) (x : ℕ) :
    (if Nat.Coprime x d then (1 : ℂ) else 0) =
      ∑ m ∈ d.divisors, if m ∣ x then (μ m : ℂ) else 0 := by
  rw [← sum_filter]
  have e : d.divisors.filter (fun m => m ∣ x) = (Nat.gcd x d).divisors := by
    ext y
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd.ne',
      (Nat.gcd_pos_of_pos_right x hd).ne', and_comm]
  rw [e]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd x d))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  exact h.symm

theorem sum_on_multiples {d m : ℕ} (hd : 0 < d) (hm : m ∣ d)
    {z : ℂ} (hz : IsPrimitiveRoot z d) :
    ∑ x ∈ range d with m ∣ x, z ^ x = if m = d then 1 else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hm hd
  have e : ∑ x ∈ range d with m ∣ x, z ^ x = ∑ i ∈ range (d/m), (z^m)^i := by
    symm
    refine sum_bij' (fun i _ => m*i) (fun x _ => x/m) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.dvd_mul_right _ _⟩
      simpa only [Nat.mul_div_cancel' hm] using Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hp
    · intro x hx
      rw [mem_range]
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [Nat.mul_div_cancel' (mem_filter.mp hx).2, Nat.mul_div_cancel' hm]
      exact mem_range.mp (mem_filter.mp hx).1
    · intro i _
      exact Nat.mul_div_cancel_left i hp
    · intro x hx
      exact Nat.mul_div_cancel' (mem_filter.mp hx).2
    · intro i _
      rw [pow_mul]
  rw [e]
  by_cases he : m = d
  · subst m
    simp [Nat.div_self hd]
  · have hmd : 1 < d/m := by
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [mul_one, Nat.mul_div_cancel' hm]
      exact lt_of_le_of_ne (Nat.le_of_dvd hd hm) he
    rw [ite_eq_right he]
    exact (hz.pow_of_dvd hp.ne' hm).geom_sum_eq_zero hmd

/-- Ramanujan sum at a unit frequency, including d = 1. -/
theorem ramanujan {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) :
    ∑ x ∈ range d with Nat.Coprime x d, z ^ x = (μ d : ℂ) := by
  have e (x : ℕ) : (if Nat.Coprime x d then z ^ x else 0) =
      ∑ m ∈ d.divisors, if m ∣ x then (μ m : ℂ) * z ^ x else 0 := by
    have h := congrArg (· * z ^ x) (unit_expansion hd x)
    simpa only [sum_mul, ite_mul, one_mul, zero_mul] using h
  rw [sum_filter]
  simp_rw [e]
  rw [sum_comm]
  have h (m : ℕ) (hm : m ∈ d.divisors) : (∑ x ∈ range d,
      if m ∣ x then (μ m : ℂ) * z ^ x else 0) =
      (μ m : ℂ) * (if m = d then 1 else 0) := by
    rw [← sum_filter, ← mul_sum, sum_on_multiples hd (Nat.mem_divisors.mp hm).1 hz]
  rw [sum_congr rfl h]
  simp [mul_ite, hd.ne']

def unitsBelow (d : ℕ) := (range d).filter (fun x => Nat.Coprime x d)

/-- Amplitude at d of the ideal Fourier step in (4.6), with any block
multiplier of modulus at most one, and omitting the scalar u_h. -/
def amplitude (u f : ℕ → ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ m ∈ d.divisors, u d m * ∑ y ∈ unitsBelow m, f m y) / (d : ℂ)

def phased (z q : ℕ → ℂ) (d x : ℕ) : ℂ := z d ^ x * q d

theorem amplitude_phased (u : ℕ → ℕ → ℂ) (z q : ℕ → ℂ) (hz : ∀ d, 0 < d → IsPrimitiveRoot (z d) d) :
    amplitude u (phased z q) = lowStep u q := by
  ext d : 1
  have he (m : ℕ) (hm : m ∈ d.divisors) :
      ∑ y ∈ unitsBelow m, phased z q m y = (μ m : ℂ) * q m := by
    unfold phased unitsBelow
    rw [← sum_mul, ramanujan (Nat.pos_of_mem_divisors hm) (hz m (Nat.pos_of_mem_divisors hm))]
  rw [amplitude, lowStep]
  exact congrArg (· / (d : ℂ)) (sum_congr rfl fun m hm => congrArg (u d m * ·) (he m hm))

/-- A coordinatewise bound for the first step using the input norm B.
A uniform bound by B is sufficient for the contraction after step two. -/
theorem amplitude_first (u f : ℕ → ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1)
    {b : ℝ} (hf : ∀ d, 0 < d → ∀ x ∈ unitsBelow d, ‖f d x‖ ≤ b)
    (d : ℕ) (hd : 0 < d) : ‖amplitude u f d‖ ≤ b := by
  rw [amplitude, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have h (m : ℕ) (hm : m ∈ d.divisors) :
      ‖u d m * ∑ y ∈ unitsBelow m, f m y‖ ≤ (Nat.totient m : ℝ) * b := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hu d m)).trans ?_
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (hf m (Nat.pos_of_mem_divisors hm))).trans (le_of_eq ?_)
    have he : #(unitsBelow m) = Nat.totient m := by
      simp only [unitsBelow, Nat.totient_eq_card_coprime, Nat.coprime_comm (n := m)]
    rw [sum_const, he, nsmul_eq_mul]
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_totient, mul_comm]

/-- Ideal estimate (4.8) with arbitrary bounded multipliers at the pairs of conductors. Here q k is the
amplitude after k+1 steps, and the centered hypothesis is the vanishing of
the single Fourier coefficient at conductor one. -/
theorem ideal_contraction (z : ℕ → ℂ) (hz : ∀ d, 0 < d → IsPrimitiveRoot (z d) d)
    (u : ℕ → ℕ → ℕ → ℂ) (hu : ∀ j d m, ‖u j d m‖ ≤ 1)
    (f : ℕ → ℕ → ℂ) (q : ℕ → ℕ → ℂ)
    (h0 : q 0 = amplitude (u 0) f)
    (hr : ∀ k, q (k+1) = amplitude (u (k+1)) (phased z (q k)))
    {b σ : ℝ} (hb : 0 ≤ b) (hσ : 3/4 ≤ σ) (hm : σ = 1 ∨ f 1 0 = 0)
    (hf : ∀ d, 0 < d → ∀ x ∈ unitsBelow d, ‖f d x‖ ≤ b)
    (k d : ℕ) (hd : 0 < d) :
    ‖q (k+1) d‖ ≤ 2 * σ^(k+2) * tau d ^ 2 / d * b := by
  have hstep (i : ℕ) : q (i+1) = lowStep (u (i+1)) (q i) := by
    rw [hr, amplitude_phased _ _ _ hz]
  have hin : σ = 1 ∨ q 0 1 = 0 := by
    rcases hm with he|he
    · exact Or.inl he
    · right
      simp [h0, amplitude, unitsBelow, he]
  have hstart : ∀ d, 0 < d → ‖q 0 d‖ ≤ b := by
    rw [h0]
    exact amplitude_first _ _ (hu 0) hf
  refine (low_envelope q (fun i => u (i+1)) (fun i => hu (i+1))
    hstep hb hσ hin hstart k d hd).trans ?_
  have hp : 0 ≤ σ := by linarith
  have hx : 1 ≤ 2 * σ^2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ b * σ ^ k * tau d ^ 2 / (d : ℝ) by positivity)
  rw [one_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [pow_add]
  ring

end
end PierceResidues
