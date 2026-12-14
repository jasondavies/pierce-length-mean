module

public import PierceLast

/-!
# Counting the active last digits at a conductor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B a b d k R : ℕ} {T ξ X c : ℝ}

structure Leads (ξ T : ℝ) (B R : ℕ) (X : ℝ) where
  s : Finset ℕ
  f : ℕ → Space B
  z : ℕ → ℕ → ℂ
  pos : 0 < R
  top : log R ≤ T
  sub : s ⊆ Icc 1 R
  prior : ∀ a ∈ s, Prior ξ T (f a) X
  weight : ∀ a ∈ s, ∀ d > 0, ‖z a d‖ ≤ 1 / (R:ℝ)
  last : ∀ a ∈ s, ∀ d > 0, z a d ≠ 0 → Last ξ T a d

namespace Leads

variable (L : Leads ξ T B R X)

def active (d : ℕ) := L.s.filter fun a => L.z a d ≠ 0

def term (a d : ℕ) : Row d :=
  L.z a d • kick a d (row (L.f a) (source a d))

def input (a d : ℕ) := row (L.f a) (source a d)

theorem active_count (h : Scale ξ T) (hd : 0 < d) (hl : log d ≤ T^50) :
    ((L.active d).card:ℝ) ≤ growth T 0.0011 := by
  let Y := ⌊growth T 0.001⌋₊
  let F (a : ℕ) := (a.gcd d, a / a.gcd d)
  have sub : ∀ a ∈ L.active d, F a ∈
      Packet.channels (ξ := ξ) (T := T) d ×ˢ Icc 1 Y := by
    intro a ha
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    have h1 := L.last a ha _ hd hz
    have hp : 0 < a/a.gcd d := Nat.div_pos (Nat.gcd_le_left _ h1.pos)
      (Nat.gcd_pos_of_pos_right _ hd)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩,
      eligible_dvd h1.pos h1.test.1 (Nat.gcd_dvd_left ..)⟩,
      mem_Icc.mpr ⟨hp,Nat.le_floor ((log_growth hp).mpr h1.short)⟩⟩
  have hi : Set.InjOn F (L.active d) := by
    intro a _ b _ h
    have := congrArg (fun u : ℕ × ℕ => u.1 * u.2) h
    simpa only [F,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] using this
  have hc := card_le_card_of_injOn F (fun a ha => sub a ha) hi
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul (h.primes _ hd hl) (Nat.floor_le (growth_pos ..).le)
      (by positivity) (growth_pos ..).le).trans ?_
  rw [growth_mul]
  exact (growth_le h.time).mpr (by linarith [h.small])

def price (F : ℕ → ℕ → ℝ) (a d : ℕ) :=
  ‖L.z a d‖ * √(a.gcd d * F a (source a d))

theorem price_nonneg (F : ℕ → ℕ → ℝ) (a d : ℕ) : 0 ≤ L.price F a d :=
  mul_nonneg (norm_nonneg _) (sqrt_nonneg _)

theorem price_square (h : Scale ξ T) (F : ℕ → ℕ → ℝ) (hp : ∀ a m, 0 ≤ F a m)
    (hF : ∀ a ∈ L.s, ∑ m ∈ Icc 1 B, F a m ≤ growth T c * X^2) :
    ∑ d ∈ Icc 1 B, ∑ a ∈ L.active d, L.price F a d ^2 ≤
      growth T (gamma ξ + c) * X^2 := by
  have pr := L.pos
  have p : 0 ≤ growth T (gamma ξ+c)*X^2 := mul_nonneg (growth_pos ..).le (sq_nonneg _)
  refine le_trans (sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg
    (show L.active d ⊆ L.s from filter_subset ..) (fun _ _ _ => sq_nonneg _)) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => 1 / (R:ℝ) * (growth T (gamma ξ+c)*X^2)) ?_) ?_
  · intro a ha
    obtain ⟨pa,haR⟩ := mem_Icc.mp (L.sub ha)
    have hh : tau a ≤ growth T (gamma ξ) := h.tau a pa
      ((log_le_log (by positivity) (show (a:ℝ) ≤ R by exact_mod_cast haR)).trans
        (by linarith [L.top,h.time]))
    have le : ∑ d ∈ Icc 1 B, F a (source a d) ≤ growth T (gamma ξ+c)*X^2 := by
      rw [← growth_mul,mul_assoc]
      exact (sum_source pa B _ (hp a)).trans (mul_le_mul hh (hF a ha)
        (sum_nonneg fun _ _ => hp ..) (growth_pos ..).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hp' := hp a (source a d)
    have hq : (a.gcd d:ℝ) ≤ R := by exact_mod_cast (Nat.gcd_le_left d pa).trans haR
    rw [price, mul_pow, sq_sqrt (mul_nonneg (by positivity) hp'), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp'
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (L.weight a ha d (mem_Icc.mp hd).1) _) hq (by positivity) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left p (by rw [← div_eq_mul_one_div]
                                      exact (div_le_one (by positivity)).mpr (subset_size L.sub))

def priceSum (F : ℕ → ℕ → ℝ) (d : ℕ) := ∑ a ∈ L.active d, L.price F a d

theorem price_total (h : Scale ξ T) (hb : log B ≤ T^50) (F : ℕ → ℕ → ℝ)
    (hp : ∀ a m, 0 ≤ F a m)
    (hF : ∀ a ∈ L.s, ∑ m ∈ Icc 1 B, F a m ≤ growth T c * X^2) :
    ∑ d ∈ Icc 1 B, L.priceSum F d ^2 ≤ growth T (0.0011 + (gamma ξ+c)) * X^2 := by
  rw [← growth_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.price_square h F hp hF) (growth_pos ..).le)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (L.active_count h (mem_Icc.mp hd).1 (h.mono hb (mem_Icc.mp hd).1 (mem_Icc.mp hd).2))
      (sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,priceSum] using
    sum_mul_sq_le_sq_mul_sq (L.active d) (fun _ => (1:ℝ)) (fun a => L.price F a d)

end Leads

end

end Paper
end PierceResidues
