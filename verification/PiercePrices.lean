module

public import PierceSliceSum

/-!
# All phases needed for a distinct last digit
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {a b d m k j B : ℕ} {T ξ β X : ℝ}

/-- The zero phase with a moderate divisor, and the bounded list of
fractions with a large divisor. -/
def ratios (T : ℝ) := Icc 1 ⌊growth T 0.026⌋₊ ×ˢ Icc 1 ⌊growth T 0.026⌋₊

def survey (ξ T : ℝ) (f : Row d) :=
  sliceCost ξ T 0.02 (fun _ => 0) f +
    ∑ q ∈ ratios T, sliceCost ξ T 0.70 (fraction q.1 q.2) f

theorem sliceCost_nonneg (ξ T β : ℝ) (r : ℕ → ℕ) (f : Row d) :
    0 ≤ sliceCost ξ T β r f := sum_nonneg fun _ _ => powerRow_nonneg _

theorem survey_nonneg (ξ T : ℝ) (f : Row d) : 0 ≤ survey ξ T f :=
  add_nonneg (sliceCost_nonneg ..) (sum_nonneg fun _ _ => sliceCost_nonneg ..)

theorem survey_zero {D : ℕ} (hd : 0 < d) (hp : Projector ξ T 0.02 d D) (f : Row d) :
    powerRow (sliceRow D 0 f) ≤ survey ξ T f := by
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sliceCost_nonneg ..))
  exact single_le_sum (f := fun k => powerRow (sliceRow k 0 f)) (fun _ _ => powerRow_nonneg _)
    ((mem_targets hd).mpr ⟨hp,zero_stable _⟩)

theorem survey_ratio {D u v : ℕ} (hd : 0 < d) (hp : Projector ξ T 0.70 d D)
    (hu : 0 < u) (hv : 0 < v) (h1 : log u ≤ 0.026*T) (h2 : log v ≤ 0.026*T)
    (hc : D.Coprime v) (he : D.Coprime ((u:ℤ)-v).natAbs) (f : Row d) :
    powerRow (sliceRow D (fraction u v D) f) ≤ survey ξ T f := by
  have hh : (u,v) ∈ ratios T :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hu,Nat.le_floor ((log_growth hu).mpr h1)⟩,
      mem_Icc.mpr ⟨hv,Nat.le_floor ((log_growth hv).mpr h2)⟩⟩
  have hg := (mem_targets hd).mpr ⟨hp,fraction_stable hp.pos hc he⟩
  refine le_trans ?_ (le_add_of_nonneg_left (sliceCost_nonneg ..))
  refine le_trans ?_ (single_le_sum (fun _ _ => sliceCost_nonneg ..) hh)
  exact single_le_sum (f := fun k => powerRow (sliceRow k (fraction u v k) f))
    (fun _ _ => powerRow_nonneg _) hg

theorem ratios_count (T : ℝ) : ((ratios T).card:ℝ) ≤ growth T 0.052 := by
  have h := Nat.floor_le (growth_pos T 0.026).le
  simp only [ratios, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  refine le_trans (mul_self_le_mul_self (by positivity) h) (le_of_eq ?_)
  rw [growth_mul]
  norm_num

theorem Scale.add_growth (h : Scale ξ T) {p q r : ℝ}
    (hp : p + gamma ξ ≤ r) (hq : q + gamma ξ ≤ r) :
    growth T p + growth T q ≤ growth T r := by
  have he : 2 ≤ growth T (gamma ξ) := le_trans (by linarith [h.large]) h.cheap
  refine le_trans (add_le_add ((growth_le h.time).mpr (show p ≤ r - gamma ξ by linarith))
    ((growth_le h.time).mpr (show q ≤ r - gamma ξ by linarith))) ?_
  rw [← two_mul]
  refine le_trans (mul_le_mul_of_nonneg_right he (growth_pos ..).le) (le_of_eq ?_)
  rw [growth_mul, add_sub_cancel]

theorem survey_packet (h : Scale ξ T) (hb : log B ≤ T^50) (P : Packet ξ T)
    {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) :
    ∑ d ∈ Icc 1 B, survey ξ T (row (P.op B c f) d) ≤ growth T (-0.0065) * ‖f‖^2 := by
  unfold survey
  rw [sum_add_distrib, sum_comm]
  refine le_trans (add_le_add (P.projection h hb le_rfl (by norm_num) hc f _)
    (sum_le_sum fun q _ => P.projection h hb (by norm_num) le_rfl hc f (fraction q.1 q.2))) ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ratios_count T)
    (growth_pos ..).le)) ?_
  rw [growth_mul]
  exact h.add_growth (by linarith [h.sizes.1,h.sizes.2,h.small])
    (by linarith [h.sizes.1,h.sizes.2,h.small])

def previous (ξ T : ℝ) (d : ℕ) := (Packet.channels (ξ := ξ) (T := T) d).filter
  fun k => regular ξ T k ∧ 0.899*T ≤ log k ∧ log k ≤ T

theorem previous_count (h : Scale ξ T) (hd : 0 < d) (hl : log d ≤ T^50) :
    ((previous ξ T d).card:ℝ) ≤ growth T (54*ξ) :=
  (Nat.cast_le.mpr (card_filter_le ..)).trans (h.primes _ hd hl)

structure Prior (ξ T : ℝ) (f : Space B) (X : ℝ) : Prop where
  norm : ‖f‖^2 ≤ growth T (60*ξ) * X^2
  proj : ∑ d ∈ Icc 1 B, survey ξ T (row f d) ≤ growth T (-0.0064)*X^2
  split : ∃ q : ∀ d : ℕ, ℕ → Row d,
    (∀ d ∈ Icc 1 B, (∑ k ∈ previous ξ T d, q d k) = row f d) ∧
    (∀ d ∈ Icc 1 B, ∀ k ∈ previous ξ T d, phased k (q d k)) ∧
    (∑ d ∈ Icc 1 B, ∑ k ∈ previous ξ T d, powerRow (q d k)) ≤ growth T (60*ξ) * X^2

end

end Paper
end PierceResidues
