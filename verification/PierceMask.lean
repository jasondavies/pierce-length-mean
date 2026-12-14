module

public import PierceSigns

/-!
# A finite Möbius expansion of the weighted coprimality test
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ArithmeticFunction
open scoped Classical

noncomputable section

variable {N X q k p t m S : ℕ}

theorem power_captures (hn : 0 < N) (hk : 0 < k) (ht : k ≤ X) :
    (k / k.gcd (N^X)).Coprime N := by
  have hs : 0 < N^X := by positivity
  have hg := Nat.gcd_pos_of_pos_left (N^X) hk
  have hd : 0 < k / k.gcd (N^X) := quotient_pos hk (Nat.gcd_dvd_left ..)
  refine Nat.coprime_of_dvd fun p hp hdv hpn => ?_
  have h1 : k.factorization p ≤ X := by
    have hh := hp.pow_dvd_iff_le_factorization hk.ne' |>.mpr le_rfl
    have h2 := Nat.le_of_dvd hk hh
    exact ((Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)).le.trans h2).trans ht
  have h2 : X ≤ (N^X).factorization p := (hp.pow_dvd_iff_le_factorization hs.ne').mp
    (pow_dvd_pow_of_dvd hpn X)
  have hh := hp.factorization_pos_of_dvd hd.ne' hdv
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..), Nat.factorization_gcd hk.ne' hs.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply, inf_eq_left.mpr (h1.trans h2),tsub_self] at hh
  exact lt_irrefl _ hh

theorem Weight.coprime (ω : Weight N) (hk : 0 < k) (hc : k.Coprime N) : ω k = 1 := by
  induction k using Nat.recOnMul with
  | zero => omega
  | one =>
    have h1 := ω.mul 1 1 one_pos one_pos
    have hp : ω 1 ≠ 0 := by
      intro h
      have := ω.unit 1 one_pos
      simp [h] at this
    rw [one_mul, ← mul_one (ω 1)] at h1
    exact (mul_left_cancel₀ hp (by simpa using h1 : ω 1 * 1 = ω 1 * ω 1)).symm
  | prime p hp => exact ω.away p hp (hp.coprime_iff_not_dvd.mp hc)
  | mul a b ia ib =>
    have ha := Nat.pos_of_mul_pos_right hk
    have hb := Nat.pos_of_mul_pos_left hk
    rw [ω.mul a b ha hb, ia ha (hc.of_dvd_left (dvd_mul_right ..)),
      ib hb (hc.of_dvd_left (dvd_mul_left ..)),one_mul]

def mask (ω : Weight N) (q k : ℕ) : ℂ := if k.Coprime q then ω k else 0

theorem mask_norm (ω : Weight N) (q : ℕ) (hk : 0 < k) :
    ‖mask ω q k‖ = if k.Coprime q then (1:ℝ) else 0 := by
  unfold mask
  split <;> simp [ω.unit _ hk]

theorem mask_capture (ω : Weight N) (hn : 0 < N) (hq : q ∣ N) (hk : 0 < k) (ht : k ≤ X) :
    mask ω q k = mask ω q (k.gcd (N^X)) := by
  have hd := Nat.gcd_dvd_left k (N^X)
  have hp := Nat.gcd_pos_of_pos_left (N^X) hk
  have hl := power_captures hn hk ht
  have eq := Nat.mul_div_cancel' hd
  have hu := ω.mul _ _ hp (quotient_pos hk hd)
  rw [eq, ω.coprime (quotient_pos hk hd) hl,mul_one] at hu
  have hc : k.Coprime q ↔ (k.gcd (N^X)).Coprime q :=
    ⟨fun h => h.of_dvd_left hd,fun h => eq ▸ h.mul_left (hl.of_dvd_right hq)⟩
  simp only [mask,hc,hu]

def sieveCoeff (ω : Weight N) (q t : ℕ) :=
  ∑ d ∈ t.divisors, (moebius d : ℂ) * mask ω q (t/d)

theorem sieveCoeff_bound (ω : Weight N) (q t : ℕ) : ‖sieveCoeff ω q t‖ ≤ tau t := by
  refine (norm_sum_le ..).trans ?_
  rw [tau, ← mul_one (t.divisors.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hp := quotient_pos (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
  have h1 : ‖(moebius d:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := d))
  rw [norm_mul,mask_norm ω _ hp]
  split
  · rw [mul_one]; exact h1
  · simp

theorem sieve_recover (ω : Weight N) (q : ℕ) (hk : 0 < k) :
    ∑ t ∈ k.divisors, sieveCoeff ω q t = mask ω q k := by
  refine (sum_eq_iff_sum_mul_moebius_eq (f := sieveCoeff ω q) (g := mask ω q)).mpr ?_ k hk
  intro n _
  exact Nat.sum_divisorsAntidiagonal (fun x y => (moebius x : ℂ) * mask ω q y)

theorem sieve_gcd (ω : Weight N) (q k : ℕ) (hs : 0 < S) :
    mask ω q (k.gcd S) = ∑ t ∈ S.divisors, if t ∣ k then sieveCoeff ω q t else 0 := by
  rw [← sum_filter]
  have h : {t ∈ S.divisors | t ∣ k} = (k.gcd S).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hs.ne' (Nat.gcd_dvd_right k S)]
    refine filter_congr fun t ht => ?_
    rw [Nat.dvd_gcd_iff, and_iff_left (Nat.dvd_of_mem_divisors ht)]
  rw [h, sieve_recover ω q (Nat.gcd_pos_of_pos_right k hs)]

end

end Paper
end PierceResidues
