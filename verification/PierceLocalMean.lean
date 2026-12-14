module

public import PierceMask

/-!
# The main term of the weighted sieve as an average over a period
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {N X q k p t m S : ℕ}

theorem full_mul_count (ht : t ∣ S) (hs : 0 < S) :
    ((full S).filter (t ∣ ·)).card = S/t := by
  have hp := Nat.pos_of_dvd_of_pos ht hs
  have eq := full_scale (n := S/t) hp (fun _ => (1:ℝ))
  rw [Nat.mul_div_cancel' ht] at eq
  simpa only [sum_const, nsmul_eq_mul, mul_one,full_card,Nat.cast_inj] using eq

theorem full_coprime_average (hq : q ∣ S) (hs : 0 < S) :
    (∑ k ∈ full S, if k.Coprime q then (1:ℝ) else 0) / S = (q.totient:ℝ)/q := by
  have qp := Nat.pos_of_dvd_of_pos hq hs
  have hj := quotient_pos hs hq
  have h : ∀ n : ℕ, ∑ k ∈ full (n*q), (if k.Coprime q then (1:ℝ) else 0) =
      (n:ℝ)*q.totient := by
    intro n
    have hb : ∑ k ∈ full q, (if k.Coprime q then (1:ℝ) else 0) = q.totient := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← card_reduced_eq q,reduced]
      congr 2
      exact filter_congr (fun _ _ => Nat.coprime_comm)
    induction n with
    | zero => simp [full]
    | succ n ih =>
      rw [Nat.succ_mul,full,← Ico_add_one_right_eq_Icc,
        ← sum_Ico_consecutive _ (show 1 ≤ n*q+1 by omega) (by omega),
        show n*q+q+1 = q+1+n*q by omega, add_comm (n*q) 1,← sum_Ico_add']
      simp only [Nat.coprime_add_mul_right_left,add_comm 1 (n*q),Ico_add_one_right_eq_Icc]
      change (∑ k ∈ full (n*q), _) + ∑ k ∈ full q, _ = _
      rw [hb,ih,Nat.cast_succ,add_mul,one_mul]
  rw [← Nat.div_mul_cancel hq,h,Nat.cast_mul]
  field_simp

theorem full_gcd_mean (ω : Weight N) (q : ℕ) (hs : 0 < S) :
    (∑ k ∈ full S, mask ω q (k.gcd S)) / S =
      ∑ t ∈ S.divisors, sieveCoeff ω q t / t := by
  simp_rw [sieve_gcd ω _ _ hs]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.dvd_of_mem_divisors ht
  rw [← sum_filter,sum_const,nsmul_eq_mul, full_mul_count hd hs,Nat.cast_div_charZero hd]
  have tp := Nat.pos_of_mem_divisors ht
  have hS : (S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
  field_simp

theorem full_gcd_cap (ω : Weight N) (hq : q ∣ S) (hs : 0 < S) :
    ‖∑ t ∈ S.divisors, sieveCoeff ω q t / t‖ ≤ (q.totient:ℝ)/q := by
  rw [← full_gcd_mean ω q hs,norm_div,Complex.norm_natCast,← full_coprime_average hq hs]
  refine div_le_div_of_nonneg_right ((norm_sum_le ..).trans ?_) (by positivity)
  refine sum_le_sum fun k _ => ?_
  rw [mask_norm ω _ (Nat.gcd_pos_of_pos_right k hs)]
  simp only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_assoc, Nat.gcd_eq_right hq,le_refl]

def awayPart (S m : ℕ) := S / S.gcd (m^S)

theorem awayPart_dvd (S m : ℕ) : awayPart S m ∣ S := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem awayPart_iff (hs : 0 < S) (hm : 0 < m) :
    t ∣ awayPart S m ↔ t ∣ S ∧ t.Coprime m := by
  refine ⟨fun h => ⟨h.trans (awayPart_dvd ..),(power_captures hm hs le_rfl).of_dvd_left h⟩,?_⟩
  rintro ⟨ht,hc⟩
  rw [awayPart,Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left ..)]
  exact (((hc.pow_right S).of_dvd_right (Nat.gcd_dvd_right ..)).symm).mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left ..) ht

def sieveMean (ω : Weight N) (q S m : ℕ) :=
  ∑ t ∈ S.divisors with t.Coprime m, sieveCoeff ω q t / t

theorem sieveMean_bound (ω : Weight N) (hs : 0 < S) (hm : 0 < m)
    (hq : q ∣ S) (hc : q.Coprime m) :
    ‖sieveMean ω q S m‖ ≤ (q.totient:ℝ)/q := by
  have hp := Nat.pos_of_dvd_of_pos (awayPart_dvd S m) hs
  have he : S.divisors.filter (Nat.Coprime · m) = (awayPart S m).divisors := by
    ext t
    simp only [mem_filter,Nat.mem_divisors, awayPart_iff hs hm, hs.ne',hp.ne',
      ne_eq,not_false_eq_true,and_true]
  rw [sieveMean,he]
  exact full_gcd_cap ω ((awayPart_iff hs hm).mpr ⟨hq,hc⟩) hp

end

end Paper
end PierceResidues
