module

public import PierceSubgrid
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Divisor estimates for the grid comparison

All majorants here are independent of the digits. We first prove the
subpower bound for the divisor function. For the weighted sums used in
subgrid inversion it suffices to convolve the reciprocal divisor sum.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N n d b : ℕ}

theorem tau_mono (hn : 0 < n) (hd : d ∣ n) : tau d ≤ tau n := by
  exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^k) = (k:ℝ) + 1 := by
  rw [tau, Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_add_one]

theorem tau_submul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  by_cases h : 0 < a*b
  · have ha := Nat.pos_of_mul_pos_right h
    have hb := Nat.pos_of_mul_pos_left h
    have e : Set.SurjOn (fun x : ℕ × ℕ => x.1 * x.2)
        ↑(a.divisors ×ˢ b.divisors) ↑(a*b).divisors := by
      intro d hd
      obtain ⟨x, y, hx, hy, eq⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
      exact ⟨(x,y), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha.ne'⟩,
        Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩⟩, eq⟩
    have hc := card_le_card_of_surjOn _ e
    rw [card_product] at hc
    unfold tau
    exact_mod_cast hc
  · rw [Nat.eq_zero_of_not_pos h]
    simpa [tau] using mul_nonneg (tau_nonneg a) (tau_nonneg b)

theorem tau_log_sum (hn : 0 < n) :
    log (tau n) = ∑ p ∈ n.primeFactors, log ((n.factorization p : ℝ) + 1) := by
  rw [tau, Nat.card_divisors hn.ne', Nat.cast_prod, Real.log_prod]
  · simp
  · intro p _
    positivity

theorem log_factor_sum (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = log n := by
  have h (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p : ℝ) :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have eq := congrArg (fun x : ℕ => log (x : ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at eq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (h p hp).ne')] at eq
  simpa only [Real.log_pow] using eq.symm

theorem prime_exp_le (hn : 0 < n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p : ℝ) ≤ 2 * log n := by
  have ht : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hlog : 1 / 2 ≤ log p := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ p by exact_mod_cast ht)
    linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  have hh : (n.factorization p : ℝ) * log p ≤ log n := by
    rw [← log_factor_sum hn]
    exact single_le_sum (f := fun q => (n.factorization q : ℝ) * log q)
      (fun q _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) hp
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (n.factorization p))]

/-- Primes below y cost at most log(2L+1) each. Above y the sum of
exponents is at most L/log y. -/
theorem log_tau_bound (hn : 0 < n) {y : ℝ} (hy : 1 < y) :
    log (tau n) ≤ y * log (2 * log n + 1) + log n / log y := by
  have hp := Real.log_pos hy
  have hl := Real.log_natCast_nonneg n
  have hll : 0 ≤ log (2 * log n + 1) := Real.log_nonneg (by linarith)
  let S := n.primeFactors.filter fun p : ℕ => (p:ℝ) < y
  have hcard : (S.card : ℝ) ≤ y := by
    have sub : S ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
        Nat.le_floor (mem_filter.mp hp).2.le⟩
    exact (Nat.cast_le.mpr (show S.card ≤ ⌊y⌋₊ from by simpa using card_le_card sub)).trans
      (Nat.floor_le (by linarith))
  have hsum : ∑ p ∈ S, log ((n.factorization p : ℝ) + 1) ≤ y * log (2 * log n + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hll)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => Real.log_le_log (by positivity) ?_
    linarith [prime_exp_le hn (mem_filter.mp h).1]
  rw [tau_log_sum hn, ← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p:ℝ) < y)]
  refine add_le_add hsum ((le_div_iff₀ hp).mpr ?_)
  rw [sum_mul, ← log_factor_sum hn]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))
  intro p h
  have he : log ((n.factorization p : ℝ) + 1) ≤ n.factorization p := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n.factorization p : ℝ) + 1)]
  exact mul_le_mul he (Real.log_le_log (by linarith : 0 < y) (le_of_not_gt (mem_filter.mp h).2))
    hp.le (by positivity)


theorem eventually_log_tau (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (tau n) ≤ ε * log n := by
  let y := exp (2 / ε)
  have hy : 1 < y := Real.one_lt_exp_iff.mpr (by positivity)
  have hy0 : 0 < y := by linarith
  have little := Real.isLittleO_log_id_atTop.def (show 0 < ε / (6 * y) by positivity)
  have top : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun n : ℕ => 2 * log (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Real.log_natCast_nonneg n]) top
  filter_upwards [eventually_gt_atTop 0, t.eventually little, top.eventually (eventually_ge_atTop 1)]
    with n hn hl hg
  simp only [id, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * log n + 1),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2 * log n + 1))] at hl
  refine (log_tau_bound hn hy).trans ?_
  have eq : log n / log y = ε * log n / 2 := by
    unfold y
    rw [Real.log_exp]
    field_simp
  rw [eq]
  field_simp at hl
  nlinarith

def harmonic (n : ℕ) := ∑ d ∈ n.divisors, (1 : ℝ) / d

theorem harmonic_one_le (hn : 0 < n) : 1 ≤ harmonic n := by
  have h : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  simpa [harmonic] using (single_le_sum (f := fun d : ℕ => (1:ℝ) / d) (fun _ _ => by positivity) h)

theorem harmonic_mono (hn : 0 < n) (hd : d ∣ n) : harmonic d ≤ harmonic n :=
  sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn.ne' hd) (by intros; positivity)

/-- For nonnegative summands the triangular double divisor sum is
bounded by the corresponding unrestricted product. -/
theorem divisor_convolution (n : ℕ) (f g : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) :
    (∑ d ∈ n.divisors, ∑ b ∈ d.divisors, f b * g (d/b)) ≤
      (∑ b ∈ n.divisors, f b) * ∑ c ∈ n.divisors, g c := by
  let t := n.divisors.sigma (fun d => d.divisors)
  let e (x : Σ _ : ℕ, ℕ) := (x.2, x.1 / x.2)
  have dmem {x : Σ _ : ℕ, ℕ} (h : x ∈ t) : x.2 ∣ x.1 :=
    Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
  have inv (x : Σ _ : ℕ, ℕ) (h : x ∈ t) : (e x).1 * (e x).2 = x.1 :=
    Nat.mul_div_cancel' (dmem h)
  have inj : Set.InjOn e ↑t := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    have h1 := (inv _ h).symm.trans ((congrArg (fun x : ℕ × ℕ => x.1*x.2) eq).trans (inv _ k))
    have h2 : b = d := congrArg Prod.fst eq
    change a = c at h1
    subst c d
    rfl
  have sub : t.image e ⊆ n.divisors ×ˢ n.divisors := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp (mem_sigma.mp hx).1
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dmem hx).trans hd,hn⟩,
      Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (dmem hx)).trans hd,hn⟩⟩
  rw [sum_sigma', sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_injOn e inj sub (fun _ _ => le_rfl)
    (fun x _ _ => mul_nonneg (hf _) (hg _))

theorem tau_square_three (hn : 0 < n) :
    tau (n^2) ≤ ∑ d ∈ n.divisors, tau d := by
  have e : Set.SurjOn (fun x : Σ _ : ℕ, ℕ => x.1 * x.2)
      ↑(n.divisors.sigma fun d => d.divisors) ↑(n^2).divisors := by
    intro a ha
    have hd := Nat.dvd_of_mem_divisors ha
    rw [pow_two] at hd
    obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
    have h1 : r.lcm s ∣ n := Nat.lcm_dvd hr hs
    have h2 : r.gcd s ∣ r.lcm s := (Nat.gcd_dvd_left r s).trans (Nat.dvd_lcm_left _ _)
    have h3 := Nat.pos_of_dvd_of_pos h1 hn
    exact ⟨⟨r.lcm s, r.gcd s⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨h1,hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨h2,h3.ne'⟩⟩, (mul_comm _ _).trans (Nat.gcd_mul_lcm r s)⟩
  have h := card_le_card_of_surjOn _ e
  rw [card_sigma] at h
  unfold tau
  exact_mod_cast h


/-- Weighted convolution with one factor 1, keeping only divisors of n. -/
theorem divisor_average (n : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ d ∈ n.divisors, (∑ b ∈ d.divisors, f b) / (d:ℝ)) ≤
      (∑ b ∈ n.divisors, f b / b) * harmonic n := by
  refine le_trans (le_of_eq ?_) (divisor_convolution n (fun b => f b / b) (fun c => 1 / c)
    (fun b => div_nonneg (hf b) (by positivity)) (fun _ => by positivity))
  refine sum_congr rfl fun d _ => ?_
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  rw [← div_eq_mul_inv, div_mul_div_comm, mul_one, ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]

theorem tau_average (n : ℕ) :
    ∑ d ∈ n.divisors, tau d / d ≤ harmonic n ^ 2 := by
  simpa only [tau, harmonic, sum_const, nsmul_eq_mul, mul_one, sq] using
    divisor_average n (fun _ => 1) (by intros; norm_num)

theorem square_average (n : ℕ) :
    ∑ d ∈ n.divisors, tau (d^2) / d ≤ harmonic n ^ 3 := by
  refine le_trans (sum_le_sum fun d hd =>
    div_le_div_of_nonneg_right (tau_square_three (Nat.pos_of_mem_divisors hd))
      (by positivity : (0:ℝ) ≤ d)) ?_
  rw [pow_succ]
  exact (divisor_average n tau tau_nonneg).trans
    (mul_le_mul_of_nonneg_right (tau_average n) (by unfold harmonic; positivity))

/-- The exact sixth power in the cost of keeping both gcds. -/
theorem subgrid_cost (n : ℕ) :
    ∑ d ∈ n.divisors, tau d / d * tau (d^2) ≤ harmonic n ^ 6 := by
  let f (d : ℕ) := tau (d^2) / d
  have hf (d) : 0 ≤ f d := div_nonneg (tau_nonneg _) (by positivity)
  have b := divisor_convolution n f f hf hf
  have h : ∑ d ∈ n.divisors, f d ≤ harmonic n ^ 3 := square_average n
  have h0 : 0 ≤ ∑ d ∈ n.divisors, f d := sum_nonneg (fun _ _ => hf _)
  rw [show 6 = 3 * 2 from rfl, pow_mul, sq]
  refine le_trans (sum_le_sum ?_) (b.trans (mul_self_le_mul_self h0 h))
  intro d _
  rw [div_mul_eq_mul_div, mul_div_assoc, tau, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  have key : c * (d/c) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc)
  unfold f
  rw [div_mul_div_comm, ← Nat.cast_mul, key]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← key, mul_pow, key]
  exact tau_submul _ _

def mangoldt (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

theorem mangoldt_nonneg (n : ℕ) : 0 ≤ mangoldt n :=
  ArithmeticFunction.vonMangoldt_nonneg

theorem mangoldt_sum (n : ℕ) : ∑ d ∈ n.divisors, mangoldt d = log n :=
  ArithmeticFunction.vonMangoldt_sum

theorem log_average (n : ℕ) :
    ∑ d ∈ n.divisors, log (d:ℝ) / d ≤
      (∑ d ∈ n.divisors, mangoldt d / d) * harmonic n := by
  simpa only [mangoldt_sum] using divisor_average n mangoldt mangoldt_nonneg

end

end Paper
end PierceResidues
