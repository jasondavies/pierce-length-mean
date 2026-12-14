module

public import PierceBinError

/-!
# The cost of discarding the irregular digits at low conductors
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

theorem low_gcd (s : Scale ξ T) (_hd : 0 < d) (g : ℕ) :
    (∑ a ∈ J.rejects with a.gcd d = g, J.w a) * g ≤ growth T (4*gamma ξ) := by
  let U := J.rejects.filter fun a => a.gcd d = g
  have sub : U ⊆ J.all := fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).1
  have hg : ∀ a ∈ U, g ∣ a := by
    intro a ha
    rw [← (mem_filter.mp ha).2]
    exact Nat.gcd_dvd_left ..
  have h1 : U.card ≤ (Icc 1 (2*J.Y/g)).card := by
    refine card_le_card_of_injOn (fun a => a/g) ?_ ?_
    · intro a ha
      exact mem_Icc.mpr ⟨quotient_pos (J.positive (sub ha)) (hg _ ha),
        Nat.div_le_div_right ((mem_Ico.mp (sub ha)).2.le.trans J.ratio)⟩
    · intro a ha b hb he
      exact (Nat.mul_div_cancel' (hg a ha)).symm.trans
        ((congrArg (g * ·) he).trans (Nat.mul_div_cancel' (hg b hb)))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h1
  have h2 : (U.card:ℝ)*g ≤ 2*J.Y := by
    exact_mod_cast (Nat.mul_le_mul_right g h1).trans (Nat.div_mul_le_self _ _)
  have he : 2 ≤ growth T (gamma ξ) := by linarith [s.cheap,s.large]
  have hp := J.pos
  refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum fun a ha => J.cap (sub ha))
    (Nat.cast_nonneg _)) ?_
  rw [sum_const,nsmul_eq_mul,mul_right_comm]
  have hn := growth_pos T (3*gamma ξ)
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [show 2 * (J.Y:ℝ) * (growth T (3*gamma ξ)/J.Y) = 2 * growth T (3*gamma ξ) by field_simp]
  refine le_trans (mul_le_mul_of_nonneg_right he hn.le) (le_of_eq ?_)
  rw [growth_mul,show gamma ξ + 3*gamma ξ = 4*gamma ξ by ring]

theorem rejected_row (s : Scale ξ T) (hd : 0 < d) (hb : d ≤ B) (ht : ¬high T d)
    {c : ℕ → ℕ → ℂ} (hc : ∀ a ∈ J.rejects, ∀ d, ‖c a d‖ ≤ 1) (f : Space B) :
    powerRow (row (J.collect B J.rejects c f) d) ≤ growth T (5*gamma ξ) *
      ∑ a ∈ J.rejects, J.w a * powerRow (row f (source a d)) := by
  let G (a : ℕ) := a.gcd d
  have sub : ∀ a ∈ J.rejects, G a ∈ d.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩
  rw [J.collect_row _ _ _ hd hb, ← sum_fiberwise_of_maps_to sub,
    ← sum_fiberwise_of_maps_to sub (fun a => J.w a * powerRow (row f (source a d)))]
  have hl : log d ≤ 0.05*T := le_of_not_gt ht
  refine (powerRow_sum ..).trans (le_trans
    (mul_le_mul_of_nonneg_right (s.tau _ hd (by linarith [s.time]))
      (sum_nonneg fun _ _ => powerRow_nonneg _)) ?_)
  rw [show growth T (5*gamma ξ) = growth T (gamma ξ)*growth T (4*gamma ξ) by
    rw [growth_mul]; congr 1; ring, mul_assoc, mul_sum _ _ (growth T (4*gamma ξ))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) (growth_pos ..).le
  refine (powerRow_weighted _ _ J.w (fun _ _ => J.nonneg _)
    _ (fun _ ha => J.weighted_norm (hc _ (mem_filter.mp ha).1 _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (J.low_gcd s hd g)
    (sum_nonneg fun _ _ => mul_nonneg (J.nonneg _) (powerRow_nonneg _)))
  rw [mul_assoc, mul_sum _ _ (g:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_)
    (sum_nonneg fun _ _ => J.nonneg _)
  have he := kick_power a hd (row f (source a d))
  rw [show a.gcd d = g from (mem_filter.mp ha).2] at he
  rw [mul_left_comm (g:ℝ)]
  exact mul_le_mul_of_nonneg_left he (J.nonneg _)

theorem rejected_norm (s : Scale ξ T)
    {c : ℕ → ℕ → ℂ} (hc : ∀ a ∈ J.rejects, ∀ d, ‖c a d‖ ≤ 1) (f : Space B) :
    ‖bottom B T (J.collect B J.rejects c f)‖ ≤ growth T (-0.009*ξ) * ‖f‖ := by
  have hp : ∀ a ∈ J.rejects, a ∈ J.all := fun _ ha => (mem_filter.mp ha).1
  have hn := growth_pos T (5*gamma ξ)
  refine le_of_sq_le_sq ?_ (mul_nonneg (growth_pos ..).le (norm_nonneg _))
  rw [← power_total,mul_pow,growth_pow]
  refine le_trans (sum_le_sum (g := fun d => growth T (5*gamma ξ) *
      ∑ a ∈ J.rejects, J.w a * powerRow (row f (source a d))) ?_) ?_
  · intro d hd
    obtain ⟨hd,hb⟩ := mem_Icc.mp hd
    rw [row_bottom _ _ hd hb]
    split
    · rw [powerRow_zero]
      exact mul_nonneg hn.le (sum_nonneg fun _ _ => mul_nonneg (J.nonneg _) (powerRow_nonneg _))
    · next ht => exact J.rejected_row s hd hb ht hc f
  rw [← mul_sum, sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun a =>
    J.w a * (growth T (gamma ξ) * ‖f‖^2)) ?_) hn.le) ?_
  · intro a ha
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (J.nonneg _)
    refine (sum_source (J.positive (hp _ ha)) B (fun m => powerRow (row f m))
      (fun _ => powerRow_nonneg _)).trans ?_
    rw [power_total]
    exact mul_le_mul_of_nonneg_right
      (s.tau _ (J.positive (hp _ ha)) (by linarith [J.top (hp _ ha),s.time])) (sq_nonneg _)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (J.discard s)
    (mul_nonneg (growth_pos ..).le (sq_nonneg _))) hn.le).trans ?_
  simp only [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by
    push_cast
    linarith [s.gamma_le,s.rho_le,s.pos])) (sq_nonneg _)

theorem low_error (ω : Weight N) (s : SieveScale N ξ T) (hn : 0 < n) (hN : n ∣ N)
    (hh : h ∣ n) (hc : log h ≤ rho ξ*T) (hx : J.R ≤ X) (f : Space B) :
    ‖bottom B T (J.meanMap B ω n h f) - idealMap B T ω n h X f‖ ≤
      share n h * growth T (-0.005*ξ) * ‖f‖ := by
  have he := J.full_error ω s hn hN hh hc hx f
  rw [← J.sum_both,LinearMap.add_apply,map_add,add_sub_right_comm] at he
  have hu := J.rejected_norm s.toScale (c := fun a d => slotFactor ω n h d a)
    (fun _ ha _ => slotFactor_norm ω n h _ (J.positive (mem_filter.mp ha).1)) f
  have split : ∀ x y : Space B, ‖x‖ ≤ ‖x+y‖ + ‖y‖ := fun x y => by
    simpa using norm_sub_le (x+y) y
  refine le_trans ((split _ _).trans (add_le_add he hu)) ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans (add_le_add le_rfl (le_mul_of_one_le_left (growth_pos ..).le
    (s.share_cost hn hN hh hc))) ?_
  rw [mul_left_comm (growth T (gamma ξ)),mul_assoc (share ..),← mul_add,growth_mul,growth_mul]
  exact mul_le_mul_of_nonneg_left (s.add_growth
    (by linarith [s.small,s.sizes.1,s.sizes.2]) (by linarith [s.rho_le,s.gamma_le,s.pos]))
    (share_nonneg ..)

end Slot

end

end Paper
end PierceResidues
