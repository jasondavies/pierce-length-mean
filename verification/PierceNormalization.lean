module

public import PierceIdeal

/-!
# The scalar of the sieve for unit weights in (4.5)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {m q S h : ℕ}

/-- The unweighted sieve average is exactly the coprime density. -/
theorem sieveMean_trivial (N : ℕ) (hs : 0 < S) (hm : 0 < m)
    (hq : q ∣ S) (hc : q.Coprime m) :
    sieveMean (trivialWeight N) q S m = (portion q:ℂ) := by
  have hp := Nat.pos_of_dvd_of_pos (awayPart_dvd S m) hs
  have hd : q ∣ awayPart S m := (awayPart_iff hs hm).mpr ⟨hq,hc⟩
  have he : S.divisors.filter (Nat.Coprime · m) = (awayPart S m).divisors := by
    ext t
    simp only [mem_filter,Nat.mem_divisors,awayPart_iff hs hm,hs.ne',hp.ne',
      ne_eq,not_false_eq_true,and_true]
  rw [sieveMean,he,← full_gcd_mean _ _ hp,portion,← full_coprime_average hd hp,
    Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp only [mask,trivialWeight,Nat.coprime_iff_gcd_eq_one,Nat.gcd_assoc,Nat.gcd_eq_right hd,
    apply_ite (Complex.ofReal),Complex.ofReal_one,Complex.ofReal_zero]

/-- At every allowed low block the scalar in (4.5) is one when ω = 1. -/
theorem symbol_trivial (hn : 0 < n) (hN : n ∣ N) (hh : h ∣ n)
    (h0 : 0 < N) (hx : 0 < X) (hm : m ∣ d) (hd : 0 < d)
    (ht : ¬high T d) (hl : links n h d (d/m)) :
    symbol T (trivialWeight N) n h X d m = 1 := by
  have hq : n/h ∣ N^X := ((Nat.div_dvd_of_dvd hh).trans hN).trans
    (dvd_pow_self _ hx.ne')
  have hc := hl.2
  rw [Nat.div_div_self hm hd.ne'] at hc
  have hp : (portion (n/h):ℂ) ≠ 0 := by exact_mod_cast (portion_pos (quotient_pos hn hh)).ne'
  rw [symbol,ite_eq_left ⟨hm,hd,ht,hl⟩,sieveMean_trivial N (pow_pos h0 _)
    (Nat.pos_of_dvd_of_pos hm hd) hq (hc.symm.of_dvd_left (Nat.div_dvd_of_dvd hh)),
    div_self hp,mul_one]
  rfl

end

end Paper
end PierceResidues
