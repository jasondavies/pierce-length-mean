module

public import PierceEuler

/-!
# The harmonic cost and divisor count of the large-prime test
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {X a m n p k d P A : ℕ} {S s : Finset ℕ} {x : ℝ}

/-- Number of prime factors strictly above P, counted with multiplicity. -/
def copies (P n : ℕ) := ∑ p ∈ n.primeFactors with P < p, n.factorization p

theorem copies_mono (hn : 0 < n) (hd : d ∣ n) (P : ℕ) : copies P d ≤ copies P n := by
  have dp := Nat.pos_of_dvd_of_pos hd hn
  have le := (Nat.factorization_le_iff_dvd dp.ne' hn.ne').mpr hd
  exact le_trans (sum_le_sum fun p _ => le p)
    (sum_le_sum_of_subset (filter_subset_filter _ (Nat.primeFactors_mono hd hn.ne')))

theorem copies_Ioc (P X n : ℕ) : ∑ p ∈ Ioc P X, n.factorization p ≤ copies P n := by
  let F := (Ioc P X).filter (· ∈ n.primeFactors)
  have eq : ∑ p ∈ F, n.factorization p = ∑ p ∈ Ioc P X, n.factorization p := by
    exact sum_subset (filter_subset ..) fun _ h h' => zero_off (fun hh => h' (mem_filter.mpr ⟨h,hh⟩))
  rw [← eq]
  exact sum_le_sum_of_subset fun p h => mem_filter.mpr
    ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩

def copyFactor (P : ℕ) (x : ℝ) (p : ℕ) := if P < p then x else 1

theorem copies_prod (P n : ℕ) (x : ℝ) :
    ∏ p ∈ n.primeFactors, copyFactor P x p ^ n.factorization p = x ^ copies P n := by
  rw [copies, ← prod_pow_eq_pow_sum, prod_filter]
  refine prod_congr rfl fun p _ => ?_
  unfold copyFactor
  split <;> simp

theorem copies_moment (hX : 1 ≤ X) (hx : 1 ≤ x) (hp : 2*x ≤ P) :
    ∑ n ∈ Icc 1 X, x ^ copies P n / (n:ℝ) ≤
      exp (2 * x * log (12 + 32 * log X)) := by
  let f (p k : ℕ) := (copyFactor P x p / (p:ℝ)) ^ k
  have hd (p : ℕ) : 0 ≤ copyFactor P x p := by unfold copyFactor; split <;> linarith
  have h1 : ∀ p ∈ smallPrimes X, copyFactor P x p / (p:ℝ) ≤ 1 / 2 := by
    intro p ht
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_smallPrimes.mp ht).1.two_le
    rw [div_le_iff₀ (by linarith)]
    unfold copyFactor
    split
    · next h => linarith [(show (P:ℝ) < p by exact_mod_cast h)]
    · linarith
  have h2 (p : ℕ) : copyFactor P x p ≤ x := by unfold copyFactor; split <;> linarith
  refine le_trans ?_ ((initial_euler X f (fun p _ _ => pow_nonneg
      (div_nonneg (hd p) (by positivity)) _) (fun _ _ => pow_zero _)
      (fun p => 2*x*(1/(p:ℝ))) ?_).trans ?_)
  · refine sum_le_sum fun n hn => le_of_eq ?_
    unfold f
    simp only [div_pow, prod_div_distrib, copies_prod, real_factor_prod (mem_Icc.mp hn).1]
  · intro p h K
    refine (geom_double (div_nonneg (hd p) (by positivity)) (h1 p h) K).trans ?_
    rw [← mul_div_assoc, ← div_eq_mul_one_div]
    gcongr
    exact h2 _
  · rw [← mul_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (prime_harmonic hX (fun _ h => mem_smallPrimes.mp h)) (by positivity))

theorem copies_tail (hX : 1 ≤ X) (hx : 1 ≤ x) (hp : 2*x ≤ P) (A : ℕ) :
    ∑ n ∈ Icc 1 X with A < copies P n, 1 / (n:ℝ) ≤
      exp (2 * x * log (12 + 32 * log X)) / x^(A+1) := by
  have hp' : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ (copies_moment hX hx hp)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => by positivity))
  intro n hn
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hx (mem_filter.mp hn).2) (by positivity)

def usable (P A n : ℕ) := n.divisors.filter fun d => copies P d ≤ A

theorem usable_moment (hn : 0 < n) (P : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∑ d ∈ n.divisors, x ^ copies P d ≤
      (2 * log n + 1) ^ P * exp (4 * x * log n) := by
  let f (p k : ℕ) := copyFactor P x p ^ k
  have hp (p : ℕ) : 0 ≤ copyFactor P x p := by unfold copyFactor; split <;> linarith
  simp_rw [← copies_prod]
  refine (finite_euler n.divisors n.primeFactors
    (fun _ h => ⟨Nat.pos_of_mem_divisors h, Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors h) hn.ne'⟩) n.factorization ?_ f
      (fun p _ k => pow_nonneg (hp p) _) (fun _ _ => pow_zero _)).trans ?_
  · exact fun d h p _ => (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors h).ne' hn.ne').mpr
      (Nat.dvd_of_mem_divisors h) p
  have hl := log_natCast_nonneg n
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ P)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun p _ => sum_nonneg fun k _ =>
    pow_nonneg (hp p) _) (by positivity)
  · let U := n.primeFactors.filter fun p => p ≤ P
    have hc : U.card ≤ P := by
      have sub : U ⊆ Icc 1 P := fun p h => mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos, (mem_filter.mp h).2⟩
      simpa using card_le_card sub
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * log n + 1) hc)
    rw [← prod_const]
    refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => pow_nonneg (hp p) _) fun p h => ?_
    simpa [f, copyFactor, not_lt.mpr (mem_filter.mp h).2] using
      add_le_add_left (prime_exp_le hn (mem_filter.mp h).1) (1:ℝ)
  · let U := n.primeFactors.filter fun p => ¬p ≤ P
    have hc : (U.card:ℝ) ≤ 2 * log n :=
      (Nat.cast_le.mpr (card_filter_le ..)).trans (factor_count hn)
    have h : ∑ _ ∈ U, 2*x ≤ 4*x*log n := by
      rw [sum_const, nsmul_eq_mul]
      nlinarith
    refine le_trans ?_ (exp_le_exp.mpr h)
    rw [exp_sum]
    refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => pow_nonneg (hp p) _) fun p ht => ?_
    have hr := lt_of_not_ge (mem_filter.mp ht).2
    simp only [f, copyFactor, hr, ↓reduceIte]
    exact (geom_double hx hx' _).trans (by linarith [add_one_le_exp (2*x)])


theorem usable_bound (hn : 0 < n) (P A : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) :
    ((usable P A n).card:ℝ) ≤
      (2 * log n + 1) ^ P * exp (4 * x * log n) / x^A := by
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (usable_moment hn P hx.le hx')
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => by positivity))
  intro n hn
  exact pow_le_pow_of_le_one hx.le (by linarith) (mem_filter.mp hn).2

theorem usable_exp (hn : 0 < n) (P A : ℕ) (y : ℝ) (hy : log 2 ≤ y) :
    ((usable P A n).card:ℝ) ≤
      exp (P * log (2 * log n + 1) + 4 * exp (-y) * log n + A * y) := by
  have h : exp (-y) ≤ 1/2 := by
    rw [exp_neg, ← one_div, one_div_le_one_div (by positivity) (by norm_num)]
    exact (log_le_iff_le_exp (by norm_num)).mp hy
  have hl := log_natCast_nonneg n
  rw [exp_add, exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity)]
  simpa only [exp_neg, inv_pow, div_inv_eq_mul] using usable_bound hn P A (exp_pos (-y)) h

end

end Paper
end PierceResidues
