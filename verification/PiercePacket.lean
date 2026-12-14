module

public import PierceScale

/-!
# A bin of digits at a fixed scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B Y a d m g : ℕ} {T ξ : ℝ} {s t : Finset ℕ}

/-- All coefficients are measured against the original bin probabilities,
even after deleting some or all of the summands. -/
structure Packet (ξ T : ℝ) where
  Y : ℕ
  digits : Finset ℕ
  w : ℕ → ℝ
  pos : 0 < Y
  size : 0.9 * T ≤ log Y
  support : ∀ a ∈ digits, Y ≤ a ∧ a ≤ 2*Y ∧ log a ≤ T ∧ regular ξ T a
  weight : ∀ a ∈ digits, 0 ≤ w a ∧ w a ≤ growth T (3 * gamma ξ) / Y
  mass : ∑ a ∈ digits, w a ≤ 1

theorem subset_size (h : s ⊆ Icc 1 Y) : (s.card:ℝ) ≤ Y :=
  Nat.cast_le.mpr (by simpa using card_le_card h)

theorem mod_count (hd : 0 < d) (hs : ∀ a ∈ s, a ≤ Y)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD d]) :
    (s.card:ℝ) ≤ 1 + (Y:ℝ) / d := by
  have inj : Set.InjOn (fun a => a/d) s := by
    intro a ha b hb he
    have hh : a%d = b%d := hc a ha b hb
    change a/d = b/d at he
    exact (Nat.mod_add_div a d).symm.trans (by rw [hh,he,Nat.mod_add_div])
  have h1 : s.card ≤ (range (Y/d+1)).card := card_le_card_of_injOn _ (fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs a ha)))) inj
  rw [card_range] at h1
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast Nat.div_mul_le_self Y d)) _

namespace Packet

variable (P : Packet ξ T)

theorem positive (ha : a ∈ P.digits) : 0 < a := P.pos.trans_le (P.support a ha).1

theorem top (ha : a ∈ P.digits) : log a ≤ T := (P.support a ha).2.2.1

theorem test (ha : a ∈ P.digits) : regular ξ T a := (P.support a ha).2.2.2

theorem nonneg (ha : a ∈ P.digits) : 0 ≤ P.w a := (P.weight a ha).1

theorem sum_le (hs : s ⊆ P.digits) :
    ∑ a ∈ s, P.w a ≤ (s.card:ℝ) * (growth T (3*gamma ξ) / P.Y) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => (P.weight a (hs ha)).2

theorem sum_mod (hd : 0 < d) (hs : s ⊆ P.digits)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD d]) :
    ∑ a ∈ s, P.w a ≤ (1/(P.Y:ℝ) + 2/(d:ℝ)) * growth T (3*gamma ξ) := by
  have hp := P.pos
  refine (P.sum_le hs).trans ((mul_le_mul_of_nonneg_right
    (mod_count hd (fun a ha => (P.support a (hs ha)).2.1) hc)
    (by exact div_nonneg (growth_pos ..).le (by positivity))).trans (le_of_eq ?_))
  push_cast
  field_simp

theorem sum_divisible (hd : 0 < d) (hs : s ⊆ P.digits) (h : ∀ a ∈ s, d ∣ a) :
    ∑ a ∈ s, P.w a ≤ (2 * growth T (3*gamma ξ)) / d := by
  have h1 : s.card ≤ (Icc 1 (2*P.Y/d)).card := by
    refine card_le_card_of_injOn (fun a => a/d) ?_ ?_
    · intro a ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (P.positive (hs ha)) (h a ha)) hd,
        Nat.div_le_div_right (P.support a (hs ha)).2.1⟩
    · intro a ha b hb he
      exact (Nat.mul_div_cancel' (h a ha)).symm.trans
        ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (h b hb)))
  have hp := P.pos
  have h2 : (s.card:ℝ) ≤ (↑(2*P.Y):ℝ) / d := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
    refine (Nat.cast_le.mpr h1).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    exact_mod_cast Nat.div_mul_le_self (2*P.Y) d
  refine (P.sum_le hs).trans ((mul_le_mul_of_nonneg_right h2
    (div_nonneg (growth_pos ..).le (by positivity))).trans (le_of_eq ?_))
  push_cast
  field_simp

theorem class_weight (hs : s ⊆ P.digits) (_hd : 0 < d)
    (hc : ∀ a ∈ s, a.gcd d = g) (hg : 0 < g) :
    ∑ a ∈ s, P.w a ≤ (2 * growth T (3*gamma ξ)) / g := by
  refine P.sum_divisible hg hs (fun a ha => ?_)
  rw [← hc a ha]
  exact Nat.gcd_dvd_left ..

def byGcd (d g : ℕ) : Finset ℕ := P.digits.filter fun a => a.gcd d = g

def channels (d : ℕ) := d.divisors.filter (eligible ξ T)

theorem routes (hd : 0 < d) : ∀ a ∈ P.digits, a.gcd d ∈ channels (ξ := ξ) (T := T) d := by
  intro a ha
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩,
    eligible_dvd (P.positive ha) (P.test ha).1 (Nat.gcd_dvd_left ..)⟩

theorem sum_routes {E : Type*} [AddCommMonoid E] (hd : 0 < d) (f : ℕ → E) :
    ∑ g ∈ channels (ξ := ξ) (T := T) d, ∑ a ∈ P.byGcd d g, f a =
      ∑ a ∈ P.digits, f a :=
  sum_fiberwise_of_maps_to (P.routes hd) f

theorem gcd_weight (h : Scale ξ T) (hd : 0 < d) (g : ℕ) :
    (∑ a ∈ P.byGcd d g, P.w a) * g ≤ growth T (4*gamma ξ) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simpa using (growth_pos T (4*gamma ξ)).le
  refine le_trans ((le_div_iff₀ (by positivity : (0:ℝ)<g)).mp
    (P.class_weight (filter_subset ..) hd (fun _ ha => (mem_filter.mp ha).2) hg)) ?_
  have h2 : 2 ≤ growth T (gamma ξ) := le_trans (by linarith [h.large]) h.cheap
  refine le_trans (mul_le_mul_of_nonneg_right h2 (growth_pos ..).le) (le_of_eq ?_)
  rw [growth_mul]
  congr 1
  ring

end Packet

end

end Paper
end PierceResidues
