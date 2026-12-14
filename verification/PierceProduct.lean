module

public import PierceProfile

/-!
# Uniform control of products of ideal maps and arbitrary continuations
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B d n N h g X j k : ℕ} {T ξ σ b : ℝ} {f : Space B}

theorem bounded.mono {x y : ℝ} (hf : bounded x f) (hxy : x ≤ y) : bounded y f :=
  fun _ hd => (hf _ hd).trans hxy

theorem Scale.pow_cost (s : Scale ξ T) (hj : (j:ℝ) ≤ T^20) : (j:ℝ) ≤ growth T (gamma ξ) := by
  refine hj.trans ?_
  rw [growth,← log_le_iff_le_exp (by have := s.time; positivity),log_pow]
  push_cast
  linarith [s.room,log_nonneg (by linarith [s.large] : 1 ≤ T)]

theorem Scale.poly_cost (s : Scale ξ T) :
    poly T 4.51 ≤ growth T (gamma ξ) := by
  rw [poly,growth,growth,exp_le_exp]
  linarith [s.room,log_nonneg (by linarith [s.large] : 1 ≤ T)]

theorem Scale.cheap_const (s : Scale ξ T) {c : ℝ} (hc : c ≤ 1000000) :
    c ≤ growth T (gamma ξ) := by linarith [s.cheap,s.large]

theorem envelope.profile_zero {E : ℝ} (hf : envelope Refined.B f E) :
    envelope (profile 0) f E := by
  intro d hd v
  rw [profile,baseMajor_eq hd]
  exact hf _ hd v

theorem ideal_bound (s : Scale ξ T) (hr : MomentReady T) (U : ℕ → Ideal T)
    (f : Space B) (hs : 3/4 ≤ σ) (hm : σ = 1 ∨ noMass f) (j : ℕ) :
    ‖idealRun U f j‖ ≤ growth T (2*gamma ξ) * (σ^j * ‖f‖) := by
  have hp : 0 < σ := by linarith
  have hg := growth_pos T (gamma ξ)
  rw [show growth T (2*gamma ξ) = growth T (gamma ξ)*growth T (gamma ξ) by
    rw [growth_mul,two_mul]]
  match j with
  | 0 =>
    rw [idealRun,pow_zero,one_mul,← sq]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (s.cheap_const (by norm_num)))
  | 1 =>
    rw [idealRun,idealRun,pow_one]
    refine ((U 0).bound s f).trans ?_
    rw [← mul_assoc _ σ, mul_assoc _ _ σ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hg.le
      (by nlinarith [s.cheap_const (by norm_num : (2:ℝ) ≤ 1000000)])) (norm_nonneg _)
  | r+2 =>
    have he := (ideal_decay U f (norm_nonneg _) hs hm (cap_norm f) r).profile_zero
    rw [ite_self] at he
    refine (he.norm hr (by positivity) ((ideal_range U f (r+1)).mono
      (by linarith [s.time])) (by decide)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul s.poly_cost (s.cheap_const (by norm_num : (3:ℝ) ≤ 1000000))
        (by norm_num) hg.le) (by positivity)) (norm_nonneg _)) (le_of_eq ?_)
    ring

theorem idealRun_linear (U : ℕ → Ideal T) (k : ℕ) :
    ∃ M : Space B →ₗ[ℂ] Space B, ∀ f, M f = idealRun U f k := by
  induction k with
  | zero => exact ⟨LinearMap.id,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih
    exact ⟨((U k).map B).comp M,fun f => by rw [LinearMap.comp_apply,hM,idealRun]⟩

def prepend (H : Ideal T) (U : ℕ → Ideal T) : ℕ → Ideal T
  | 0 => H
  | j+1 => U j

theorem idealRun_prepend (H : Ideal T) (U : ℕ → Ideal T) (k : ℕ) (f : Space B) :
    idealRun (prepend H U) f (k+1) = idealRun U (H.map B f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [idealRun,prepend,ih]
                 rfl

def speed (σ : ℝ) (f : Space B) := σ = 1 ∨ noMass f

theorem speed.smul (hf : speed σ f) (z : ℂ) : speed σ (z • f) :=
  hf.imp_right fun h => h.smul _

theorem speed.sub {g : Space B} (hf : speed σ f) (hg : speed σ g) : speed σ (f-g) := by
  by_cases he : σ = 1
  · exact .inl he
  exact .inr ((hf.resolve_left he).sub (hg.resolve_left he))

theorem speed.sum {ι : Type*} (s : Finset ι) {F : ι → Space B}
    (h : ∀ i ∈ s, speed σ (F i)) : speed σ (∑ i ∈ s, F i) := by
  by_cases he : σ = 1
  · exact .inl he
  exact .inr (noMass_sum s fun i hi => (h i hi).resolve_left he)

end

end Paper
end PierceResidues
