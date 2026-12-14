module

public import PierceReindex

/-!
# The unit permutation and the sieve on a fixed conductor block
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N n h g m d a B X : ℕ} {T ξ : ℝ}

def rowSum (f : Row d) := ∑ x ∈ unitsAt d, f x

def phaseRow (d : ℕ) (c : ℂ) : Row d := fun x => phase d (-x.val) * c

theorem orbit_sum [NeZero (d/g)] (hg : g ∣ d) (hc : h.Coprime (d/g)) (f : Row (d/g)) :
    ∑ v : (ZMod (d/g))ˣ, orbit hg hc v f = phaseRow d (rowSum f) := by
  funext x
  simp only [Finset.sum_apply,orbit,← mul_sum,phaseRow,rowSum,unitsAt_all]
  congr 1
  exact Fintype.sum_equiv ((Equiv.mulLeft (-unitOfCoprime _ hc)).trans
    (Equiv.mulRight (unitsMap (Nat.div_dvd_of_dvd hg) x))) _ _ fun _ => rfl

namespace Slot

variable (J : Slot ξ T)

def unitWeight (ω : Weight N) (n h g : ℕ) (v : (ZMod m)ˣ) :=
  ω (h*g) * (rawMass ω (n/h) J.Y J.R (h*g) v / (binMass J.Y J.R:ℂ))

theorem unitWeight_eq (ω : Weight N) (n h g : ℕ) (v : (ZMod m)ˣ) :
    J.unitWeight ω n h g v =
    ∑ a ∈ J.all with unitLine (h*g) v a, J.unitTerm ω n h g a := by
  simp only [unitWeight,rawMass,all,unitTerm,sum_div,mul_sum,mul_div_assoc]

theorem unit_sum [NeZero (d/g)] (ω : Weight N) (hn : 0 < n)
    (hd : 0 < d) (hh : h ∣ n) (hg : g ∣ d) (hl : links n h d g) (f : Space B) :
    ∑ a ∈ J.all, J.summand ω n h g d a f =
    ∑ v : (ZMod (d/g))ˣ, J.unitWeight ω n h g v • orbit hg (hl.cop hh) v (row f (d/g)) := by
  simp only [unitWeight_eq,sum_filter,sum_smul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  by_cases hv : ∃ v : (ZMod (d/g))ˣ, unitLine (h*g) v a
  · obtain ⟨v,hv⟩ := hv
    rw [sum_eq_single v, ite_eq_left hv]
    · exact J.term_eq ω (J.positive ha) hn hd hh hg hl hv f
    · intro u _ ne
      rw [ite_eq_right (fun he => ne (Units.ext (he.2.symm.trans hv.2))),zero_smul]
    · simp
  · rw [J.term_exit ω hn hd f hv]
    exact (sum_eq_zero fun v _ => by rw [ite_eq_right (fun he => hv ⟨v,he⟩),zero_smul]).symm

theorem unit_absent (ω : Weight N) (hl : ¬links n h d g) (f : Space B) :
    ∑ a ∈ J.all, J.summand ω n h g d a f = 0 := by
  refine sum_eq_zero fun a _ => ?_
  rw [summand]
  split
  · next he =>
    rw [slotFactor_zero ω he (fun h => hl (route_links h)),mul_zero,zero_smul]
  · rfl

end Slot

def mainCoeff (ω : Weight N) (n h X g m : ℕ) :=
  ω (h*g) * (sieveMean ω (n/h) (N^X) m / ((h:ℂ)*g*m))

theorem unit_sieve [NeZero (d/g)] (ω : Weight N) (s : SieveScale N ξ T)
    (J : Slot ξ T) (hn : 0 < n) (hN : n ∣ N) (hh : h ∣ n) (hg : g ∣ d)
    (hd : 0 < d) (hc : log h ≤ rho ξ*T) (hx : J.R ≤ X) (hl : ¬high T d) :
    ∑ v : (ZMod (d/g))ˣ, ‖J.unitWeight ω n h g v - mainCoeff ω n h X g (d/g)‖ ≤
      share n h / g * growth T (-0.00017) := by
  have hp := Nat.pos_of_dvd_of_pos hh hn
  have gp := Nat.pos_of_dvd_of_pos hg hd
  have h1 : log (↑(h*g):ℝ) ≤ 0.1*T := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_right (s.sizes.2.trans s.small) s.time.le
    unfold high at hl
    linarith [log_dvd hd hg,s.time]
  have h2 := (log_dvd hd (Nat.div_dvd_of_dvd hg)).trans (le_of_not_gt hl)
  simp only [Slot.unitWeight,mainCoeff,← mul_sub,norm_mul,ω.unit _ (Nat.mul_pos hp gp),one_mul]
  exact normalized_sieve ω s J (quotient_pos hn hh) ((Nat.div_dvd_of_dvd hh).trans hN)
    gp hp hx h1 h2

end

end Paper
end PierceResidues
