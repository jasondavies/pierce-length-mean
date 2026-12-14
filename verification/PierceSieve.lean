module

public import PierceLineBounds

/-!
# Finite weighted sieve with summation over residue classes
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {N X Y R D m q t : ℕ} {T ξ : ℝ}

def rawMass (ω : Weight N) (q Y R D : ℕ) (v : (ZMod m)ˣ) :=
  ∑ a ∈ Ico Y R with unitLine D v a, mask ω q (a/D) / a

theorem rawMass_eq (ω : Weight N) (hn : 0 < N) (hq : q ∣ N) (hy : 1 ≤ Y)
    (hx : R ≤ X) (D : ℕ) (v : (ZMod m)ˣ) :
    rawMass ω q Y R D v =
      ∑ t ∈ (N^X).divisors with t.Coprime m, sieveCoeff ω q t * classMass Y R D t v := by
  have hs : 0 < N^X := by positivity
  have inner : ∀ a ∈ Ico Y R, unitLine D v a →
      mask ω q (a/D) = ∑ t ∈ (N^X).divisors with t.Coprime m,
        if t ∣ a/D then sieveCoeff ω q t else 0 := by
    intro a ha hl
    rw [mask_capture ω hn hq (quotient_pos (hy.trans (mem_Ico.mp ha).1) hl.1)
      (((Nat.div_le_self ..).trans (mem_Ico.mp ha).2.le).trans hx),
      sieve_gcd ω _ _ hs,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t ∣ a/D
    · rw [ite_eq_left (hl.coprime.of_dvd_left ht)]
    · simp [ht]
  rw [rawMass,sum_filter]
  simp only [classMass, sum_filter (s := Ico Y R),Complex.ofReal_sum,mul_sum]
  rw [sum_comm (s := (N^X).divisors.filter _)]
  refine sum_congr rfl fun a ha => ?_
  by_cases hl : unitLine D v a
  · rw [ite_eq_left hl,inner a ha hl,sum_div]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t ∣ a/D <;> simp [hl,ht,div_eq_mul_inv]
  · simp [hl]

theorem rawMass_error (ω : Weight N) (hn : 0 < N) (hq : q ∣ N) (hy : 1 ≤ Y)
    (hx : R ≤ X) (D : ℕ) (v : (ZMod m)ˣ) :
    rawMass ω q Y R D v - sieveMean ω q (N^X) m * (binMass Y R:ℂ) / (D*m) =
      ∑ t ∈ (N^X).divisors with t.Coprime m, sieveCoeff ω q t *
        ((classMass Y R D t v - binMass Y R / ((D:ℝ)*t*m) : ℝ) : ℂ) := by
  rw [rawMass_eq ω hn hq hy hx,sieveMean,sum_mul,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  push_cast
  ring

theorem rawMass_total [NeZero m] (ω : Weight N) (h : Scale ξ T) (hn : 0 < N)
    (hq : q ∣ N) (hd : 0 < D) (hy : 1 ≤ Y) (hr : Y ≤ R) (hx : R ≤ X)
    (h1 : log D ≤ 0.1*T) (h2 : log m ≤ 0.05*T)
    (h3 : 0.9*T ≤ log Y) (h4 : log R ≤ T) :
    ∑ v : (ZMod m)ˣ, ‖rawMass ω q Y R D v -
      sieveMean ω q (N^X) m * (binMass Y R:ℂ) / (D*m)‖ ≤
        growth T (-0.00024) / D * exp (16 * gcdRate N 0.001) := by
  simp_rw [rawMass_error ω hn hq hy hx]
  have he : 0 ≤ growth T (-0.00024)/D := div_nonneg (growth_pos ..).le (by positivity)
  refine le_trans (sum_le_sum fun _ _ => norm_sum_le ..) ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset (Nat.Coprime · m) _)
      (fun t _ _ => mul_nonneg (norm_nonneg _) (slope_zero _)))
    (sieve_tilt ω q hn ((hy.trans hr).trans hx))) he)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs, ← mul_sum]
  rw [mul_left_comm (growth .. / _)]
  exact mul_le_mul_of_nonneg_left (line_cost h hd hy hr (Nat.pos_of_mem_divisors ht)
    hc h1 h2 h3 h4) (norm_nonneg _)

end

end Paper
end PierceResidues
