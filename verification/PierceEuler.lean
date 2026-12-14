module

public import PierceEarly

/-!
# Finite Euler products for positive majorants
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {X a m n p k : ℕ} {S s : Finset ℕ} {f : ℕ → ℕ → ℝ} {x : ℝ}

theorem zero_off (h : p ∉ n.primeFactors) : n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

theorem prod_factors (h : n.primeFactors ⊆ S) (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, f p 0 = 1) :
    ∏ p ∈ S, f p (n.factorization p) =
      ∏ p ∈ n.primeFactors, f p (n.factorization p) :=
  (prod_subset h (fun p hp h' => by rw [zero_off h', hf p hp])).symm

theorem real_factor_prod (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = (n:ℝ) := by
  have h : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  exact_mod_cast h

theorem finite_euler (s S : Finset ℕ) (hs : ∀ n ∈ s, 0 < n ∧ n.primeFactors ⊆ S)
    (K : ℕ → ℕ) (hk : ∀ n ∈ s, ∀ p ∈ S, n.factorization p ≤ K p)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, ∀ k, 0 ≤ f p k) (h1 : ∀ p ∈ S, f p 0 = 1) :
    ∑ n ∈ s, ∏ p ∈ n.primeFactors, f p (n.factorization p) ≤
      ∏ p ∈ S, ∑ k ∈ range (K p + 1), f p k := by
  let b (n : ℕ) (p : S) := n.factorization p.val
  have inj : Set.InjOn b s := by
    intro m hm n hn h
    refine Nat.eq_of_factorization_eq' (hs m hm).1.ne' (hs n hn).1.ne' ?_
    ext p
    by_cases hp : p ∈ S
    · exact congrFun h ⟨p,hp⟩
    · rw [zero_off (mt (fun h => (hs m hm).2 h) hp), zero_off (mt (fun h => (hs n hn).2 h) hp)]
  rw [← prod_attach, ← univ_eq_attach, prod_univ_sum]
  refine sum_injected b (fun n hn => Fintype.mem_piFinset.mpr
    fun p => mem_range.mpr (Nat.lt_succ_of_le (hk n hn p.val p.property))) inj ?_
    (fun _ _ => prod_nonneg fun p _ => hf p.val p.property _)
  intro n hn
  rw [univ_eq_attach]
  unfold b
  rw [prod_attach S (fun p => f p (n.factorization p)), prod_factors (hs _ hn).2 f h1]

theorem euler_exp (s S : Finset ℕ) (hs : ∀ n ∈ s, 0 < n ∧ n.primeFactors ⊆ S)
    (K : ℕ → ℕ) (hk : ∀ n ∈ s, ∀ p ∈ S, n.factorization p ≤ K p)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, ∀ k, 0 ≤ f p k) (h1 : ∀ p ∈ S, f p 0 = 1)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, ∑ k ∈ range (K p + 1), f p k ≤ 1 + g p) :
    ∑ n ∈ s, ∏ p ∈ n.primeFactors, f p (n.factorization p) ≤ exp (∑ p ∈ S, g p) := by
  rw [exp_sum]
  refine (finite_euler s S hs K hk f hf h1).trans (prod_le_prod₀
    (fun p hp => sum_nonneg fun _ _ => hf p hp _) fun p hp => (hg p hp).trans ?_)
  rw [add_comm]
  exact add_one_le_exp _

theorem geom_double (hx : 0 ≤ x) (hx' : x ≤ 1/2) (K : ℕ) :
    ∑ k ∈ range (K+1), x^k ≤ 1 + 2*x := by
  induction K with
  | zero => simp; linarith
  | succ K ih =>
    rw [sum_range_succ', pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    nlinarith


theorem factor_count (hn : 0 < n) : (n.primeFactors.card:ℝ) ≤ 2 * log n := by
  rw [← log_factor_sum hn, mul_sum, ← mul_one (n.primeFactors.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have e : 1 ≤ (n.factorization p : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization]))
  have hl : 1/2 ≤ log (p:ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ p by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  nlinarith

theorem smooth_primes (hn : 0 < n) (hs : S ⊆ n.primeFactors) :
    exp (∑ p ∈ S, 1 / (p:ℝ)) ≤ 2 * harmonic n := by
  refine le_trans ?_ (totient_harmonic hn)
  have sub := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p:ℝ)) hs
    (fun _ _ _ => by positivity)
  refine (exp_le_exp.mpr sub).trans ?_
  rw [exp_sum, totient_ratio hn]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p hp => ?_
  have h1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have h2 : 0 < (p:ℝ)-1 := by linarith
  have h3 : 0 < (p:ℝ) := by linarith
  rw [← le_log_iff_exp_le (by positivity)]
  refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  ring

theorem factorial_harmonic (hX : 1 ≤ X) :
    harmonic X.factorial ≤ 6 + 16 * log X := by
  have hp := Nat.factorial_pos X
  by_cases h : 1 ≤ log (X.factorial:ℝ)
  · refine (harmonic_bound hp h).trans ?_
    have h1 : log (X.factorial:ℝ) ≤ (X:ℝ)^2 := by
      have le := Real.log_le_log (show (0:ℝ) < X.factorial by positivity)
        (show (X.factorial:ℝ) ≤ (X:ℝ)^X by exact_mod_cast Nat.factorial_le_pow X)
      rw [log_pow] at le
      nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (show (0:ℝ) < X by positivity)) (Nat.cast_nonneg (α := ℝ) X)]
    have h2 := log_le_log (by linarith : 0 < log (X.factorial:ℝ)) h1
    rw [log_pow] at h2
    norm_num at h2
    linarith
  · have sub : X.factorial.divisors ⊆ Icc 1 X.factorial := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
      ((harmonic_initial hp).trans ?_)
    linarith [log_natCast_nonneg X]

theorem prime_harmonic (hX : 1 ≤ X) (hs : ∀ p ∈ S, p.Prime ∧ p ≤ X) :
    ∑ p ∈ S, 1 / (p:ℝ) ≤ log (12 + 32 * log X) := by
  have h := log_natCast_nonneg X
  rw [le_log_iff_exp_le (by positivity)]
  refine (smooth_primes (Nat.factorial_pos X) ?_).trans ?_
  · intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1,
      Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2, (Nat.factorial_pos X).ne'⟩
  · linarith [factorial_harmonic hX]

def smallPrimes (X : ℕ) := (Icc 1 X).filter Nat.Prime

theorem mem_smallPrimes : p ∈ smallPrimes X ↔ p.Prime ∧ p ≤ X := by
  rw [smallPrimes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem initial_euler (X : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ smallPrimes X, ∀ k, 0 ≤ f p k)
    (h1 : ∀ p ∈ smallPrimes X, f p 0 = 1) (g : ℕ → ℝ)
    (hg : ∀ p ∈ smallPrimes X, ∀ K : ℕ, ∑ k ∈ range (K+1), f p k ≤ 1 + g p) :
    ∑ n ∈ Icc 1 X, ∏ p ∈ n.primeFactors, f p (n.factorization p) ≤
      exp (∑ p ∈ smallPrimes X, g p) := by
  refine euler_exp _ _ ?_ (fun _ => X) ?_ f hf h1 g (fun p hp => hg p hp _)
  · intro n hn
    refine ⟨(mem_Icc.mp hn).1,fun p hp => ?_⟩
    exact mem_smallPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hn).2⟩
  · intro n hn p hp
    exact Nat.factorization_le_of_le_pow ((mem_Icc.mp hn).2.trans
      ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_left (mem_smallPrimes.mp hp).1.two_le X)))


end

end Paper
end PierceResidues
