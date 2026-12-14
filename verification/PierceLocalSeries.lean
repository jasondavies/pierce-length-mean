module

public import PierceProfile

/-!
# Euler factor estimates with a polynomial prime-power bound
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {p m : ℕ} {v₀ c : ℝ} {F : ℕ → ℕ → ℝ}

def higherSeries (c : ℝ) (m k : ℕ) := c * ((k:ℝ)+3)^m * ((1:ℝ)/2)^k

def higherTail (c : ℝ) (m : ℕ) := ∑' k, higherSeries c m k

theorem higher_summable (c : ℝ) (m : ℕ) : Summable (higherSeries c m) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(1:ℝ)/2‖ < 1)).comp_injective
      (show Function.Injective (fun k : ℕ => k+3) from fun _ _ e => Nat.add_right_cancel e)
  refine (h.mul_left (8*c)).congr ?_
  intro k
  simp only [Function.comp_apply,higherSeries,Nat.cast_add,Nat.cast_ofNat,pow_add]
  ring

theorem higher_nonneg (hc : 0 ≤ c) (m : ℕ) : 0 ≤ higherTail c m :=
  tsum_nonneg (fun _ => by unfold higherSeries; positivity)

theorem series_higher (hp : p.Prime) (hc : 0 ≤ c) (m k : ℕ)
    (h : F p (k+2) ≤ c * ((↑(k+2:ℕ):ℝ)+1)^m) :
    F p (k+2) / (p:ℝ)^(k+2) ≤ higherSeries c m k / (p:ℝ)^2 := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [pow_add (p:ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans (div_le_div₀ (by positivity) h (by positivity : 0 < (2:ℝ)^k)
    (pow_le_pow_left₀ (by norm_num) hp' k)) ?_
  simp only [Nat.cast_add,Nat.cast_ofNat,higherSeries,div_pow,one_pow]
  rw [show (k:ℝ)+2+1 = k+3 by ring]
  exact le_of_eq (by ring)

def primeCost (v₀ c : ℝ) (p : ℕ) := v₀ / (p:ℝ) + c / (p:ℝ)^(1+1/2:ℝ)

theorem series_bound {b : ℝ} (hp : p.Prime) (hc : 0 ≤ c) (hb : 0 ≤ b) (hv : 0 ≤ v₀)
    (h₀ : F p 0 = 1) (h₁ : F p 1 ≤ v₀ + b / √(p:ℝ))
    (h₂ : ∀ k : ℕ, 2 ≤ k → F p k ≤ c * ((k:ℝ)+1)^m) (K : ℕ) :
    ∑ k ∈ range (K+1), F p k / (p:ℝ)^k ≤ 1 + primeCost v₀ (b+higherTail c m) p := by
  have hT := higher_nonneg hc m
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have g : F p 0 / (p:ℝ)^0 = 1 := by simp [h₀]
  rcases K with _|K
  · rw [sum_range_one,g]
    exact le_add_of_nonneg_right (by unfold primeCost; positivity)
  have h1 : F p 1 / (p:ℝ)^1 ≤ primeCost v₀ b p := by
    refine (div_le_div_of_nonneg_right h₁ (by positivity)).trans (le_of_eq ?_)
    rw [primeCost,(sqrt_split hp).1,pow_one]
    ring
  rw [sum_range_succ',g,add_comm,sum_range_succ',add_comm _ (F p 1 / (p:ℝ)^1)]
  refine add_le_add_right ((add_le_add h1
    (sum_le_sum fun k _ => series_higher hp hc m k (h₂ (k+2) (by omega)))).trans ?_) _
  rw [← sum_div]
  have hh : ∑ k ∈ range K, higherSeries c m k ≤ higherTail c m :=
    (higher_summable c m).sum_le_tsum _ (fun _ _ => by unfold higherSeries; positivity)
  refine (add_le_add_right (div_le_div₀ hT hh (by positivity) (sqrt_split hp).2) _).trans
    (le_of_eq ?_)
  unfold primeCost
  ring

def primeRemainder (c : ℝ) := c * ∑' n : ℕ, 1 / (n:ℝ)^(1+1/2:ℝ)

theorem primeCost_sum (hx : 1 ≤ X) (hv : 0 ≤ v₀) (hc : 0 ≤ c) :
    ∑ p ∈ smallPrimes X, primeCost v₀ c p ≤
      v₀ * log (12+32*log X) + primeRemainder c := by
  simp only [primeCost,sum_add_distrib]
  have hs := prime_harmonic hx (S := smallPrimes X) (fun _ h => mem_smallPrimes.mp h)
  have ht := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/2)).sum_le_tsum
    (smallPrimes X) (fun i _ => by positivity)
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hs hv)
    (mul_le_mul_of_nonneg_left ht hc))
  simp only [mul_sum,mul_one_div]

end

end Paper
end PierceResidues
