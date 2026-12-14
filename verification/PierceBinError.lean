module

public import PierceModel

/-!
# Low operator error before excluding the irregular digits
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {N n h g d a B X : ℕ} {T ξ : ℝ}

namespace Slot

variable (J : Slot ξ T)

def weighted (c : ℕ → ℕ → ℂ) (a d : ℕ) := (J.w a : ℂ) * c a d

def collect (B : ℕ) (U : Finset ℕ) (c : ℕ → ℕ → ℂ) :=
  ∑ a ∈ U, transport B a (J.weighted c a)

theorem weighted_norm {c : ℕ → ℕ → ℂ} (hc : ‖c a d‖ ≤ 1) : ‖J.weighted c a d‖ ≤ J.w a := by
  rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (J.nonneg _)]
  exact mul_le_of_le_one_right (J.nonneg a) hc

theorem collect_row (U : Finset ℕ) (c : ℕ → ℕ → ℂ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (J.collect B U c f) d =
      ∑ a ∈ U, J.weighted c a d • kick a d (row f (source a d)) := by
  rw [collect, LinearMap.sum_apply]
  funext x
  rw [row_sum, Finset.sum_apply]
  exact sum_congr rfl fun a _ => by rw [transport_row _ _ _ hd hb]

def fullMap (B : ℕ) (ω : Weight N) (n h : ℕ) :=
  J.collect B J.all (fun a d => slotFactor ω n h d a)

theorem full_row (ω : Weight N) (n h : ℕ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (J.fullMap B ω n h f) d = ∑ g ∈ d.divisors, J.block ω n h d g f := by
  rw [fullMap,J.collect_row _ _ _ hd hb]
  simp only [block,summand]
  rw [sum_comm (s := d.divisors)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq,ite_eq_left (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩)]
  rfl

theorem full_error (ω : Weight N) (s : SieveScale N ξ T) (hn : 0 < n) (hN : n ∣ N)
    (hh : h ∣ n) (hc : log h ≤ rho ξ*T) (hx : J.R ≤ X) (f : Space B) :
    ‖bottom B T (J.fullMap B ω n h f) - idealMap B T ω n h X f‖ ≤
      growth T (gamma ξ)*(share n h * growth T (-0.00017))*‖f‖ := by
  refine low_matrix s.toScale f _ (mul_nonneg (share_nonneg ..) (growth_pos ..).le) ?_ ?_
  · intro d hd hb ht
    funext x
    rw [row_sub,row_bottom _ _ hd hb,ite_eq_left ht,ideal_high ω _ _ _ _ hd hb ht,
      sub_self,Pi.zero_apply]
  · intro d hd hb ht
    refine ⟨fun g => J.block ω n h d g f - idealPiece T ω n h X d g f,?_,
      fun g hg => J.block_error ω s hn hN hh (Nat.dvd_of_mem_divisors hg) hd hc hx ht f⟩
    funext x
    rw [sum_sub_distrib,row_sub,row_bottom _ _ hd hb,ite_eq_right ht,
      J.full_row _ _ _ _ hd hb,ideal_parts _ _ _ _ _ _ hd hb,Pi.sub_apply]

def meanMap (B : ℕ) (ω : Weight N) (n h : ℕ) :=
  J.packet.op B (J.weighted (fun a d => slotFactor ω n h d a))

theorem sum_both (B : ℕ) (ω : Weight N) (n h : ℕ) :
    J.meanMap B ω n h + J.collect B J.rejects (fun a d => slotFactor ω n h d a) = J.fullMap B ω n h := by
  exact sum_filter_add_sum_filter_not J.all (regular ξ T) _

theorem fits_weighted (ω : Weight N) (n h : ℕ) : J.packet.fits (J.weighted (fun a d => slotFactor ω n h d a)) :=
  fun _ ha _ => J.weighted_norm (slotFactor_norm ω _ _ _ (J.packet.positive ha))

theorem mean_bound (s : Scale ξ T) (hb : log B ≤ T^50) (ω : Weight N)
    (n h : ℕ) (f : Space B) : ‖J.meanMap B ω n h f‖ ≤ growth T (30 * ξ) * ‖f‖ :=
  J.packet.basic s hb (J.fits_weighted ω n h) f

end Slot

end

end Paper
end PierceResidues
