module

public import PierceCenter

/-!
# The mass and coordinate bounds of a selected prefix
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def loads (A C n : ℕ) (P : Gate) (r : Div n) :=
  ∑ u ∈ acceptedSet A C n P with gain n u = r.val, mass A C u

theorem loads_pos (A C n : ℕ) (P : Gate) (r : Div n) : 0 ≤ loads A C n P r :=
  sum_nonneg fun _ _ => mass_nonneg ..

theorem loads_sum (hn : 0 < n) (ha : 0 < A) (hc : A ≤ C) (P : Gate) :
    ∑ r, loads A C n P r ≤ 1 := by
  rw [show loads A C n P = fun r : Div n =>
    ∑ u ∈ acceptedSet A C n P with gain n u = r.val, mass A C u by rfl,
    sum_coe_sort n.divisors (fun r : ℕ => ∑ u ∈ acceptedSet A C n P with gain n u = r, mass A C u)]
  rw [sum_fiberwise_of_maps_to (fun u (_ : u ∈ acceptedSet A C n P) =>
    Nat.mem_divisors.mpr ⟨gain_dvd n u,hn.ne'⟩)]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => mass_nonneg ..)).trans (mass_sum ha hc).le

theorem batch_cap (hn : 0 < n) (ha : 0 < A) (ω : Weight N)
    {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) (P : Gate) (B C : ℕ) (r : Div n) :
    capRow (batch n B q ω A C P (initialState hn B) r) (loads A C n P r) := by
  intro d hd x
  rw [batch_component,synthesis,row_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun u hu => ?_)
  rw [row_smul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (cap_wave _ _ _ hd x)).trans
    (colour_abs hq ω ha (mem_filter.mp (mem_filter.mp hu).1).1)

theorem batch_reset (hn : 0 < n) (ha : 0 < A) (hc : A ≤ C) (ω : Weight N)
    {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) (P : Gate) (hb : 1 ≤ B) :
    volume (resetState (batch n B q ω A C P (initialState hn B))) ≤ 1 := by
  refine le_trans (sum_le_sum fun r _ => ?_) (loads_sum hn ha hc P)
  rw [resetState,norm_smul,uniform_norm hb,mul_one]
  exact batch_cap hn ha ω hq _ _ _ _ _ Nat.zero_lt_one _

theorem batch_support (hn : 0 < n) (ha : 0 < A) (ω : Weight N)
    (P : Gate) (q : ℕ → ℂ) (hp : ∀ u ∈ words A C, P n u → product u ≤ Q)
    (B : ℕ) (r : Div n) :
    Supports (residual r) Q (batch n B q ω A C P (initialState hn B) r) := by
  rw [batch_component,synthesis]
  refine supports_sum _ _ fun u hu => ?_
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  obtain ⟨hu,hP⟩ := mem_filter.mp hu
  have hpu := product_pos (words_sub ha hu)
  have hr : residual r = after n u := by rw [residual,← he]; rfl
  rw [hr,← word_uniform hn]
  refine (((uniform_support n B).word hn hpu).mono ?_).smul _
  rw [one_mul]
  exact hp _ hu hP

theorem batch_start (s : OrderScale N ξ T) (hn : 0 < n) (ha : 0 < A) (hc : A ≤ C)
    (ω : Weight N) {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) (P : Gate) (hb : 1 ≤ B)
    (h : volume (batch n B q ω A C P (initialState hn B)) ≤ poly T 5.06) :
    Start ξ T (3/4) 1 (centered (batch n B q ω A C P (initialState hn B))) 1 := by
  refine ⟨le_rfl,by norm_num,fun r => Or.inr (center_nomass hb _),zero_le_one,?_,by simp,
    loads A C n P,loads_pos A C n P,loads_sum hn ha hc P,fun r =>
    (batch_cap hn ha ω hq P B C r).center (loads_pos ..) hb⟩
  refine (mul_le_mul_of_nonneg_left ((center_volume hb _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (growth_pos ..).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (s.cheap_const (by norm_num))
    (s.grow (by norm_num)) (poly_pos ..).le (growth_pos ..).le) (growth_pos ..).le).trans ?_
  rw [growth_mul,growth_mul,← growth_zero T]
  exact (growth_le s.time).mpr (by linarith [s.gamma_le,s.rho_le,s.pos])


end

end Paper
end PierceResidues
