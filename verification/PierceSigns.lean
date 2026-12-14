module

public import PierceColumns

/-!
# The gcd split of a bin average
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {a d y : ℕ} {ξ T : ℝ} {b : ℕ → ℕ → ℂ}

def largeSign (T : ℝ) (y a d : ℕ) := log y - 0.0001*T ≤ log (a.gcd d)

def high (T : ℝ) (d : ℕ) := 0.05*T < log d

namespace Packet

variable (P : Packet ξ T)

theorem large_digit (h : Scale ξ T) (ha : a ∈ P.digits) (hl : largeSign T P.Y a d) :
    plusOnly ξ T a d := by
  have hp := P.positive ha
  have gp := Nat.gcd_pos_of_pos_left d hp
  have hy := P.pos
  have hm : log 2 ≤ gamma ξ*T := (log_le_iff_le_exp (by norm_num)).mpr
    ((show (2:ℝ) ≤ 100000*T by linarith [h.large]).trans h.cheap)
  have hx := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (P.support a ha).2.1)
  rw [Nat.cast_mul,Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hx
  unfold largeSign at hl
  refine ⟨⟨hp,P.top ha,P.test ha,?_⟩,by linarith [P.size,h.time]⟩
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_left ..), log_div (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (h.sizes.1.trans (h.sizes.2.trans h.small)) h.time.le,h.time]

theorem small_digit (ha : a ∈ P.digits) (hl : ¬largeSign T P.Y a d) :
    0.0001*T ≤ log (↑(a/a.gcd d):ℝ) := by
  have hp := P.positive ha
  have gp := Nat.gcd_pos_of_pos_left d hp
  have hm := log_le_log (Nat.cast_pos.mpr P.pos) (Nat.cast_le.mpr (P.support a ha).1)
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_left ..), log_div (by positivity) (by positivity)]
  unfold largeSign at hl
  linarith

theorem signs_plus (h : Scale ξ T)
    (hc : ∀ a ∈ P.digits, ∀ d > 0, b a d ≠ 0 → largeSign T P.Y a d) :
    P.leading b :=
  fun _ ha d hd hz => P.large_digit h ha (hc _ ha d hd hz)

theorem signs_minus
    (hc : ∀ a ∈ P.digits, ∀ d > 0, b a d ≠ 0 → ¬largeSign T P.Y a d ∧ high T (source a d)) :
    P.following b := fun _ ha d hd hz =>
  ⟨(hc _ ha d hd hz).2,P.small_digit ha (hc _ ha d hd hz).1⟩

end Packet

end

end Paper
end PierceResidues
