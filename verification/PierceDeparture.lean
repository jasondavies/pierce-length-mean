module

public import PiercePrepare

/-!
# One or two unrestricted steps after a low output
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

theorem OrderScale.exit_cost (s : OrderScale N ξ T) :
    poly T 4.51 * (harmonic N * (harmonic N * 3)) + 1 ≤ poly T 4.525 := by
  have hn := zero_le_one.trans (harmonic_one_le s.number)
  have hp := (poly_pos T 0.003).le
  have h : poly T 4.51 * (harmonic N * (harmonic N * 3)) ≤ poly T 4.52 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul s.small_cost
      (mul_le_mul s.small_cost (s.cst (by norm_num)) (by norm_num) hp)
      (by positivity) hp) (poly_pos ..).le).trans ?_
    rw [poly_mul,poly_mul,poly_mul]
    exact (poly_le s.largeT).mpr (by norm_num)
  have h0 := poly_one s.largeT.le (by norm_num : (0:ℝ) ≤ 4.52)
  refine (add_le_add h h0).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (s.cst (by norm_num)) (poly_pos ..).le).trans ?_
  rw [poly_mul]
  exact (poly_le s.largeT).mpr (by norm_num)

theorem Start.defect (s : Scale ξ T) (h : Start ξ T σ o f Z) (j : ℕ) :
    growth T (2*rho ξ) * (growth T (2*rho ξ) *
      (growth T (-0.0025*ξ) * (σ^j * volume f))) ≤ σ^j*Z := by
  have hp := h.nonneg
  have hv := volume_pos f
  rw [← mul_assoc,← mul_assoc,growth_mul,growth_mul,mul_left_comm _ (σ^j)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h.norm) (by positivity)
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.rho_le,s.pos])) hv

namespace Window

variable (W : Window ξ T) (ω : Weight N) (p q : Mode)

theorem departure (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (ho : o+2 ≤ j) (hj : (j:ℝ) ≤ T^20) :
    budget W.C (W.advance ω p (low T (W.frame ω f j))) ≤ poly T 4.525 * (σ^j * Z) ∧
    budget W.C (W.advance ω q (W.advance ω p (low T (W.frame ω f j)))) ≤
      poly T 4.525 * (σ^j * Z) := by
  obtain ⟨U,V,he,hu,hv,hb⟩ := W.prepare ω s hd h ho hj
  have ht := s.time
  have hp := h.nonneg
  have hz := h.pos
  have hn := harmonic_one_le s.number
  have hg := growth_one ht.le (show 0 ≤ 2*rho ξ by have := s.rho_pos; positivity)
  have h1 := W.advance_profile ω p hd s.number hu
  have h2 := W.advance_profile ω q hd s.number h1
  have h3 := W.advance_tight ω p s.toScale (fun r R => (hv r R).mono (by linarith))
  have h4 := W.advance_tight ω q s.toScale (fun r R =>
    (W.advance_size ω p hv r R).mono (by linarith))
  have h5 := (h4.trans (mul_le_mul_of_nonneg_left (h3.trans
    (mul_le_mul_of_nonneg_left hb (growth_pos ..).le)) (growth_pos ..).le)).trans
    (h.defect s.toScale _)
  have h6 := h3.trans ((le_mul_of_one_le_left (mul_nonneg (growth_pos ..).le (budget_pos ..))
    hg).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (growth_pos ..).le)
      (growth_pos ..).le).trans (h.defect s.toScale _)))
  have h7 : poly T 4.51 * (harmonic N * (harmonic N * (3*σ^j * Z))) + σ^j * Z ≤
      poly T 4.525 * (σ^j * Z) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right s.exit_cost
      (by positivity : 0 ≤ σ^j * Z))
    ring
  rw [he,advance_add,advance_add]
  constructor
  · refine (budget_add ..).trans ((add_le_add ((h1.norm s.ready (by linarith)
      (by decide) W.C).trans ?_) h6).trans h7)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hn)
      (poly_pos ..).le
  · exact (budget_add ..).trans ((add_le_add
      (h2.norm s.ready (by linarith) (by decide) W.C) h5).trans h7)

end Window


end

end Paper
end PierceResidues
