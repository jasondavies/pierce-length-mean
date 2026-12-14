module

public import PierceSlots

/-!
# The probability of a removed divisor and the normalized sieve
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N n q h g m d Y X : ℕ} {T ξ : ℝ}

def portion (q : ℕ) := (q.totient:ℝ)/q
def share (n h : ℕ) := portion (n/h)/h

theorem portion_pos (hq : 0 < q) : 0 < portion q :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (by positivity)

theorem portion_nonneg (q : ℕ) : 0 ≤ portion q := div_nonneg (by positivity) (by positivity)

theorem share_pos (hn : 0 < n) (hd : h ∣ n) : 0 < share n h :=
  div_pos (portion_pos (quotient_pos hn hd)) (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hn))

theorem share_nonneg (n h : ℕ) : 0 ≤ share n h := div_nonneg (portion_nonneg _) (by positivity)

theorem share_eq (hn : 0 < n) (hd : h ∣ n) : share n h = ((n/h).totient:ℝ)/n := by
  rw [share,portion, Nat.cast_div_charZero hd]
  have := Nat.pos_of_dvd_of_pos hd hn
  field_simp

theorem share_sum (hn : 0 < n) : ∑ h ∈ n.divisors, share n h = 1 := by
  have he : ∑ h ∈ n.divisors, (n/h).totient = n := by
    have h1 : ∀ i ∈ n.divisors, n/i ∈ n.divisors := fun i hi =>
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hi),hn.ne'⟩
    have h2 : ∀ i ∈ n.divisors, n/(n/i) = i := by
      intro i hi
      have hd := Nat.dvd_of_mem_divisors hi
      exact Nat.eq_of_mul_eq_mul_left (quotient_pos hn hd)
        ((Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hd)).trans (Nat.div_mul_cancel hd).symm)
    refine Eq.trans ?_ (Nat.sum_totient n)
    refine sum_bij (fun i _ => n/i) h1 ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb eq
      exact (h2 a ha).symm.trans ((congrArg (n/·) eq).trans (h2 b hb))
    · exact fun i hi => ⟨n/i,h1 i hi,h2 i hi⟩
  refine (sum_congr rfl fun _ hd => share_eq hn (Nat.dvd_of_mem_divisors hd)).trans ?_
  rw [← sum_div,← Nat.cast_sum,he,div_self (by positivity)]

theorem SieveScale.portion_cost (s : SieveScale N ξ T) (hq : 0 < q) (hd : q ∣ N) :
    1 ≤ portion q * growth T (gamma ξ) := by
  have ht := s.phi q hq (s.mono s.level hq (Nat.le_of_dvd s.number hd))
  rw [← inv_le_iff_one_le_mul₀' (portion_pos hq),portion,inv_div]
  exact ht

theorem SieveScale.share_cost (s : SieveScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hh : h ∣ n) (hc : log h ≤ rho ξ*T) :
    1 ≤ share n h * growth T (2*rho ξ) := by
  have h0 := s.portion_cost (quotient_pos hn hh) ((Nat.div_dvd_of_dvd hh).trans hd)
  have hp := Nat.pos_of_dvd_of_pos hh hn
  rw [share,div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  refine ((log_growth hp).mpr hc).trans ?_
  refine (le_mul_of_one_le_left (growth_pos ..).le h0).trans ?_
  rw [mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_left ((growth_le s.time).mpr
    (by linarith [s.sizes.1])) (portion_nonneg _)

theorem SieveScale.sieve_loss (s : SieveScale N ξ T) (hq : 0 < q) (hd : q ∣ N)
    (J : Slot ξ T) :
    growth T (-0.00024) * exp (16*gcdRate N 0.001) ≤
      portion q * growth T (-0.00017) * binMass J.Y J.R := by
  have he : exp (16*gcdRate N 0.001) ≤ growth T (gamma ξ) := exp_le_exp.mpr s.saving
  refine (mul_le_mul_of_nonneg_left he (growth_pos ..).le).trans ?_
  have hi := mul_le_mul (s.portion_cost hq hd) J.width zero_le_one
    (mul_nonneg (portion_nonneg _) (growth_pos ..).le)
  rw [one_mul] at hi
  refine (le_mul_of_one_le_right (mul_nonneg (growth_pos ..).le (growth_pos ..).le) hi).trans ?_
  rw [growth_mul]
  calc
    _ = portion q * (growth T (-0.00024+gamma ξ)*growth T (gamma ξ)*growth T (3*gamma ξ)) *
        binMass J.Y J.R := by ring
    _ ≤ _ := by
      rw [growth_mul,growth_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((growth_le s.time).mpr
        (by linarith [s.small,s.sizes.1,s.sizes.2])) (portion_nonneg _)) J.mass_pos.le

theorem normalized_sieve [NeZero m] (ω : Weight N) (s : SieveScale N ξ T)
    (J : Slot ξ T) (hq : 0 < q) (hq' : q ∣ N) (hg : 0 < g) (hh : 0 < h)
    (hx : J.R ≤ X) (h1 : log (↑(h*g):ℝ) ≤ 0.1*T) (h2 : log m ≤ 0.05*T) :
    ∑ v : (ZMod m)ˣ, ‖rawMass ω q J.Y J.R (h*g) v / (binMass J.Y J.R:ℂ) -
      sieveMean ω q (N^X) m / ((h:ℂ)*g*m)‖ ≤
        portion q / h / g * growth T (-0.00017) := by
  have hp := J.mass_pos
  have he := rawMass_total ω s.toScale s.number hq' (Nat.mul_pos hh hg)
    J.pos J.order.le hx h1 h2 J.start J.stop
  have hz : (binMass J.Y J.R:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← mul_le_mul_iff_left₀ hp, sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (he.trans ?_)
  · conv_lhs => rhs; rw [← Real.norm_of_nonneg hp.le,← Complex.norm_real]
    rw [← norm_mul,Nat.cast_mul]
    congr 1
    field_simp
  · rw [Nat.cast_mul]
    have he := div_le_div_of_nonneg_right (s.sieve_loss hq hq' J)
      (by positivity : 0 ≤ (h:ℝ)*g)
    convert he using 1 <;> ring

end

end Paper
end PierceResidues
