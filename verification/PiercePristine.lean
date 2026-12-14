module

public import PierceProduct

/-!
# Ideal and error estimates stable under further low steps
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B d n N h g X i j k : ℕ} {T ξ σ b M : ℝ} {f : Space B}

def seedSize (j : ℕ) (M b : ℝ) := if j = 2 then M else b

structure Pristine (ξ T σ : ℝ) (j : ℕ) (f : Space B) (M b : ℝ) : Prop where
  future : ∀ U : ℕ → Ideal T, ∀ k, ‖idealRun U f k‖ ≤
    growth T (2*gamma ξ) * (σ^(j+k) * M)
  refined : ∀ U : ℕ → Ideal T, ∀ k, 2 ≤ j+k →
    envelope (profile 0) (idealRun U f k) (3 * σ^(j+k) * seedSize (j+k) M b)

structure Defect (ξ T σ : ℝ) (j : ℕ) (f : Space B) (M : ℝ) : Prop where
  future : ∀ U : ℕ → Ideal T, ∀ k, ‖idealRun U f k‖ ≤
    (j:ℝ) * growth T (-0.004*ξ) * (σ^(j+k) * M)

def LowFit (ξ T σ : ℝ) (j : ℕ) (f : Space B) (M b : ℝ) :=
  ∃ u v, f = u + v ∧ Pristine ξ T σ j u M b ∧ Defect ξ T σ j v M

def emptyIdeal (T : ℝ) : Ideal T := ⟨fun _ _ => 0,by simp,by simp⟩

theorem Pristine.now (p : Pristine ξ T σ j f M b) :
    ‖f‖ ≤ growth T (2*gamma ξ) * (σ^j * M) := p.future (fun _ => emptyIdeal T) 0

theorem Pristine.sharp (p : Pristine ξ T σ j f M b) (hj : 2 ≤ j) :
    envelope (profile 0) f (3*σ^j * seedSize j M b) :=
  p.refined (fun _ => emptyIdeal T) 0 hj

theorem Defect.now (p : Defect ξ T σ j f M) (s : Scale ξ T) (hs : 0 ≤ σ)
    (hj : (j:ℝ) ≤ T^20) (hm : 0 ≤ M) :
    ‖f‖ ≤ growth T (-0.0025*ξ) * (σ^j * M) := by
  refine (p.future (fun _ => emptyIdeal T) 0).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_right (s.pow_cost hj) (growth_pos ..).le).trans ?_
  rw [growth_mul]
  exact (growth_le s.time).mpr (by linarith [s.gamma_le,s.rho_le,s.pos])

theorem LowFit.now (p : LowFit ξ T σ j f M b) (s : Scale ξ T) (hs : 0 ≤ σ)
    (hj : (j:ℝ) ≤ T^20) (hm : 0 ≤ M) :
    ‖f‖ ≤ growth T (3*gamma ξ) * (σ^j * M) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := p
  refine (norm_add_le _ _).trans ((add_le_add hu.now (hv.now s hs hj hm)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (s.add_growth (by linarith) (by linarith [s.gamma_pos,s.pos]))
    (by positivity)

theorem envelope.smul {W : ℕ → ℝ} {E : ℝ} (h : envelope W f E) (z : ℂ) :
    envelope W (z • f) (‖z‖ * E) := by
  intro d hd x
  rw [row_smul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ hd _) (norm_nonneg _)

theorem ideal_smul (U : ℕ → Ideal T) (f : Space B) (z : ℂ) (k : ℕ) :
    idealRun U (z • f) k = z • idealRun U f k := by
  obtain ⟨L,he⟩ := idealRun_linear (B := B) U k
  rw [← he,map_smul,he]

theorem Pristine.next (p : Pristine ξ T σ j f M b) (H : Ideal T) {w : ℝ} (hw : 0 ≤ w) :
    Pristine ξ T σ (j+1) ((w:ℂ) • H.map B f) (w*M) (w*b) := by
  constructor
  · intro U k
    rw [ideal_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
      ← idealRun_prepend]
    refine (mul_le_mul_of_nonneg_left (p.future _ _) hw).trans (le_of_eq ?_)
    rw [show j+1+k = j+(k+1) by omega]; ring
  · intro U k hk
    rw [ideal_smul,← idealRun_prepend, show j+1+k = j+(k+1) by omega]
    have he := (p.refined (prepend H U) (k+1) (by omega)).smul (w:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw] at he
    convert he using 1
    unfold seedSize
    split <;> ring

theorem Defect.zero (T ξ σ M : ℝ) (j B : ℕ) (hs : 0 ≤ σ) (hp : 0 ≤ M) :
    Defect ξ T σ j (0 : Space B) M := by
  constructor
  intro U k
  obtain ⟨L,he⟩ := idealRun_linear (B := B) U k
  rw [← he,map_zero,norm_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (growth_pos ..).le) (by positivity)

theorem LowFit.start (s : Scale ξ T) (hr : MomentReady T) (f : Space B)
    (hb : 0 ≤ b) (hs : 3/4 ≤ σ) (hm : speed σ f) (hf : capRow f b) :
    LowFit ξ T σ 0 (bottom B T f) ‖f‖ b := by
  have hp : 0 ≤ σ := by linarith
  refine ⟨bottom B T f,0,(add_zero _).symm,⟨?_,?_⟩,Defect.zero _ _ _ _ _ _ hp (norm_nonneg _)⟩
  · intro U k
    rw [zero_add]
    exact (ideal_bound s hr U _ hs (hm.imp_right fun h => h.restrict _) k).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bottom_norm T f)
        (by positivity)) (growth_pos ..).le)
  · intro U k hk
    rw [zero_add] at hk ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hb' : capRow (bottom B T f) b := by
      intro d hd v
      by_cases hl : d ≤ B
      · rw [row_bottom _ _ hd hl]
        split
        · simpa
        · exact hf d hd v
      · rw [row_out _ (fun h => hl (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
        exact hb
    have he := (ideal_decay U (bottom B T f) hb hs
      (hm.imp_right fun h => h.restrict _) hb' k).profile_zero
    intro d hd v
    refine (he _ hd _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by positivity)) (div_nonneg (profile_nonneg ..) (by positivity)))
    simp only [seedSize,Nat.add_eq_right]
    split
    · exact bottom_norm ..
    · exact le_rfl

end

end Paper
end PierceResidues
