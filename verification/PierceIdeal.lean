module

public import PierceUnitSum

/-!
# The ideal matrix and the energy error of one block
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N n h g m d a B X : ℕ} {T ξ : ℝ}

/-- Coefficients for the low operator are independent of the bin. -/
def symbol (T : ℝ) (ω : Weight N) (n h X d m : ℕ) :=
  if m ∣ d ∧ 0 < d ∧ ¬high T d ∧ links n h d (d/m) then
    ω (h*(d/m)) * (sieveMean ω (n/h) (N^X) m / (portion (n/h):ℂ)) else 0

theorem symbol_bound (ω : Weight N) (hn : 0 < n) (hN : n ∣ N) (hh : h ∣ n)
    (h0 : 0 < N) (hx : 0 < X) (d m : ℕ) : ‖symbol T ω n h X d m‖ ≤ 1 := by
  have hp := Nat.pos_of_dvd_of_pos hh hn
  have qp := quotient_pos hn hh
  have hq : n/h ∣ N^X := ((Nat.div_dvd_of_dvd hh).trans hN).trans
    (dvd_pow_self _ hx.ne')
  rw [symbol]
  split
  · next h1 =>
    obtain ⟨hm,hd,_,_,hc⟩ := h1
    rw [Nat.div_div_self hm hd.ne'] at hc
    rw [norm_mul,ω.unit _ (Nat.mul_pos hp (quotient_pos hd hm)),one_mul,norm_div,
      Complex.norm_real, Real.norm_eq_abs,abs_of_pos (portion_pos qp),div_le_iff₀ (portion_pos qp),one_mul]
    exact sieveMean_bound ω (pow_pos h0 _) (Nat.pos_of_dvd_of_pos hm hd) hq
      (hc.symm.of_dvd_left (Nat.div_dvd_of_dvd hh))
  · simp

theorem symbol_active (ω : Weight N) (hn : 0 < n) (hh : h ∣ n)
    (hd : 0 < d) (hg : g ∣ d) (hl : links n h d g) (ht : ¬high T d) :
    (share n h:ℂ) * symbol T ω n h X d (d/g) / d = mainCoeff ω n h X g (d/g) := by
  have h1 : links n h d (d/(d/g)) := by rwa [Nat.div_div_self hg hd.ne']
  rw [symbol,ite_eq_left ⟨Nat.div_dvd_of_dvd hg,hd,ht,h1⟩,Nat.div_div_self hg hd.ne',
    mainCoeff,share,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_div_charZero hg]
  have hp : (portion (n/h):ℂ) ≠ 0 := by exact_mod_cast (portion_pos (quotient_pos hn hh)).ne'
  have gp : (g:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hg hd).ne'
  field_simp

theorem symbol_absent (ω : Weight N) (hd : 0 < d) (hg : g ∣ d) (hl : ¬links n h d g) :
    symbol T ω n h X d (d/g) = 0 := by
  rw [symbol,Nat.div_div_self hg hd.ne',ite_eq_right]
  exact fun h => hl h.2.2.2

def idealPiece (T : ℝ) (ω : Weight N) (n h X d g : ℕ) (f : Space B) : Row d :=
  phaseRow d ((share n h:ℂ) * symbol T ω n h X d (d/g) / d * rowSum (row f (d/g)))

theorem powerRow_zero (d : ℕ) : powerRow (0 : Row d) = 0 := by simp [powerRow]

theorem orbit_energy [NeZero (d/g)] (hd : 0 < d) (hg : g ∣ d)
    (hc : h.Coprime (d/g)) (z : (ZMod (d/g))ˣ → ℂ) (f : Row (d/g)) {W : ℝ}
    (hw : ∑ v, ‖z v‖ ≤ W/g) :
    powerRow (∑ v, z v • orbit hg hc v f) ≤ W^2/g * powerRow f := by
  have gp := Nat.pos_of_dvd_of_pos hg hd
  have np := powerRow_nonneg f
  have hs : 0 ≤ ∑ v, ‖z v‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine (powerRow_weighted _ _ (fun v => ‖z v‖) (fun _ _ => norm_nonneg _) z
    (fun _ _ => le_rfl)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (orbit_bound hd hg hc v f) (norm_nonneg (z v))) hs) ?_
  rw [← sum_mul,← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hw 2) (by positivity)).trans
    (le_of_eq ?_)
  field_simp

namespace Slot

variable (J : Slot ξ T)

def block (ω : Weight N) (n h d g : ℕ) (f : Space B) :=
  ∑ a ∈ J.all, J.summand ω n h g d a f

theorem block_error (ω : Weight N) (s : SieveScale N ξ T)
    (hn : 0 < n) (hN : n ∣ N) (hh : h ∣ n) (hg : g ∣ d)
    (hd : 0 < d) (hc : log h ≤ rho ξ*T) (hx : J.R ≤ X) (ht : ¬high T d) (f : Space B) :
    powerRow (J.block ω n h d g f - idealPiece T ω n h X d g f) ≤
      (share n h * growth T (-0.00017))^2/g * powerRow (row f (d/g)) := by
  have := NeZero.mk (quotient_pos hd hg).ne'
  have hp := powerRow_nonneg (row f (d/g))
  rw [block,idealPiece]
  by_cases hl : links n h d g
  · have hz := unit_sieve ω s J hn hN hh hg hd hc hx ht
    rw [div_mul_eq_mul_div] at hz
    rw [J.unit_sum ω hn hd hh hg hl,symbol_active ω hn hh hd hg hl ht]
    refine le_trans (le_of_eq ?_) (orbit_energy hd hg (hl.cop hh) _ (row f (d/g)) hz)
    simp only [sub_smul,sum_sub_distrib,← Finset.smul_sum,orbit_sum]
    congr 2
    funext x
    simp only [phaseRow,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [J.unit_absent ω hl, symbol_absent ω hd hg hl,mul_zero,zero_div,zero_mul]
    have he : phaseRow d 0 = 0 := by funext x; simp [phaseRow]
    rw [he,sub_zero,powerRow_zero]
    positivity

end Slot

end

end Paper
end PierceResidues
