module

public import PierceIdealRun

/-!
# Two divisor sums of the refined majorant
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.zeta

noncomputable section

variable {n d p k i j : ℕ}

def baseMajor : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else Refined.B d, by simp⟩

theorem baseMajor_eq (hd : 0 < d) : baseMajor d = Refined.B d :=
  ite_eq_right hd.ne'

theorem baseMajor_mult : IsMultiplicative baseMajor := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [baseMajor_eq one_pos]; simp [Refined.B],?_⟩
  intro a b ha hb hc
  rw [baseMajor_eq (Nat.pos_of_ne_zero (mul_ne_zero ha hb)),baseMajor_eq (Nat.pos_of_ne_zero ha),
    baseMajor_eq (Nat.pos_of_ne_zero hb),Refined.B_mul hc]

def profile : ℕ → ArithmeticFunction ℝ
  | 0 => baseMajor
  | k+1 => profile k * (↑ζ : ArithmeticFunction ℝ)

theorem profile_mult (k : ℕ) : IsMultiplicative (profile k) := by
  induction k with
  | zero => exact baseMajor_mult
  | succ k ih => rw [profile]; exact ih.mul isMultiplicative_zeta.natCast

theorem profile_next (k d : ℕ) :
    profile (k+1) d = ∑ m ∈ d.divisors, profile k m := by
  rw [profile,coe_mul_zeta_apply]

theorem profile_nonneg (k d : ℕ) : 0 ≤ profile k d := by
  induction k generalizing d with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · simp
    · rw [profile,baseMajor_eq hd]; exact Refined.B_nonneg _
  | succ k ih =>
    rw [profile_next]
    exact sum_nonneg fun _ _ => ih _

theorem profile_mono (h : i ≤ j) (d : ℕ) : profile i d ≤ profile j d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [profile_next]
    exact ih.trans (single_le_sum (f := profile j) (fun _ _ => profile_nonneg ..)
      (Nat.mem_divisors.mpr ⟨dvd_rfl,hd.ne'⟩))

theorem profile_one (k : ℕ) : profile k 1 = 1 := (profile_mult k).1

theorem profile_ge (hd : 0 < d) (k : ℕ) : 1 ≤ profile k d := by
  refine le_trans ?_ (profile_mono (Nat.zero_le k) d)
  rw [profile,baseMajor_eq hd,Refined.B]
  simpa only [prod_const_one] using prod_le_prod₀ (s := d.primeFactors)
    (f := fun _ => (1:ℝ)) (g := fun p : ℕ => 1 + 4/√(p:ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem profile_pow (hp : p.Prime) (i k : ℕ) :
    profile i (p^k) ≤ 5*((k:ℝ)+1)^i := by
  induction i generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [pow_zero,profile_one]; norm_num
    have h : 1 ≤ √(p:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
    rw [profile,baseMajor_eq (pow_pos hp.pos _),Refined.B,
      Nat.primeFactors_prime_pow hk.ne' hp,prod_singleton,pow_zero]
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hh : 4 / √(p:ℝ) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  | succ i ih =>
    rw [profile_next,Nat.sum_divisors_prime_pow hp]
    refine le_trans (sum_le_sum (g := fun _ => 5*((k:ℝ)+1)^i) (fun j hj => ?_)) ?_
    · exact (ih j).trans (by gcongr; exact Nat.le_of_lt_succ (mem_range.mp hj))
    · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,pow_succ]
      exact le_of_eq (by ring)

theorem profile_prime (hp : p.Prime) : profile 2 p = 3 + 4/√(p:ℝ) := by
  have he : profile 0 p = 1 + 4/√(p:ℝ) := by
    rw [profile,baseMajor_eq hp.pos,Refined.B,hp.primeFactors,prod_singleton]
  have h := hp.ne_one.symm
  rw [profile_next 1,hp.divisors,sum_pair h,profile_one,profile_next 0,hp.divisors,sum_pair h,profile_one,he]
  ring

theorem profile_factor (hn : 0 < n) :
    profile 2 n ^ 2 / n = ∏ p ∈ n.primeFactors,
      profile 2 (p^n.factorization p)^2 / (p:ℝ)^n.factorization p := by
  have e := (profile_mult 2).multiplicative_factorization (profile 2) hn.ne'
  rw [prod_div_distrib,prod_pow,real_factor_prod hn,e]
  simp only [Finsupp.prod,Nat.support_factorization]

end

end Paper
end PierceResidues
