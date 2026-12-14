module

public import PierceSignal

/-!
# A product of ideal low operators with varying symbols
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {B d m j : ℕ} {T σ b : ℝ} {f : Space B}

/-- The ideal maps use the same conductor cutoff as the digit operators. -/
structure Ideal (T : ℝ) where
  u : ℕ → ℕ → ℂ
  cap : ∀ d m, ‖u d m‖ ≤ 1
  low : ∀ d, 0 < d → high T d → ∀ m, u d m = 0

def Ideal.map (U : Ideal T) (B : ℕ) := lowModel B U.u

theorem Ideal.bound {ξ : ℝ} (s : Scale ξ T) (U : Ideal T) (f : Space B) :
    ‖U.map B f‖ ≤ growth T (gamma ξ) * ‖f‖ := model_norm s U.u U.cap U.low f

def idealRun (U : ℕ → Ideal T) (f : Space B) : ℕ → Space B
  | 0 => f
  | k+1 => (U k).map B (idealRun U f k)

def amps (U : ℕ → Ideal T) (f : Space B) : ℕ → ℕ → ℂ
  | 0 => amplitude (U 0).u (asNat f)
  | k+1 => amplitude (U (k+1)).u (PierceResidues.phased root (amps U f k))

theorem asNat_phased {a : ℕ → ℂ} (hd : 0 < d)
    (he : row f d = phaseRow d (a d)) (k : ℕ) (hk : k ∈ unitsBelow d) :
    asNat f d k = PierceResidues.phased root a d k := by
  rw [asNat,dite_eq_left (mem_filter.mp hk).2,he,phaseRow,coe_unitOfCoprime,
    PierceResidues.phased,root_power hd]

theorem amps_eq (U : ℕ → Ideal T) (f : Space B) (j d : ℕ) (hd : 0 < d) (hb : d ≤ B) :
    row (idealRun U f (j+1)) d = phaseRow d (amps U f j d) := by
  induction j generalizing d with
  | zero =>
    rw [idealRun,idealRun,Ideal.map,model_row _ _ hd hb,signal_eq,amps]
  | succ j ih =>
    rw [idealRun,Ideal.map,model_row _ _ hd hb,signal_eq,amps]
    refine congrArg (phaseRow d) ?_
    simp only [amplitude]
    congr 1
    refine sum_congr rfl fun m hm => congrArg (_ * ·) ?_
    have hp := Nat.pos_of_mem_divisors hm
    exact sum_congr rfl (asNat_phased hp (ih m hp
      ((Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hm)).trans hb)))

theorem amps_value (U : ℕ → Ideal T) (f : Space B) (j d : ℕ) (hd : 0 < d)
    (ht : high T d) : amps U f j d = 0 := by
  cases j <;> simp [amps,amplitude,Ideal.low _ _ hd ht]

def envelope (w : ℕ → ℝ) (f : Space B) (E : ℝ) :=
  ∀ d, 0 < d → ∀ v, ‖row f d v‖ ≤ w d / d * E

theorem ideal_decay (U : ℕ → Ideal T) (f : Space B) (hb : 0 ≤ b) (hs : 3/4 ≤ σ)
    (hm : σ = 1 ∨ noMass f) (hf : capRow f b) (j : ℕ) :
    envelope Refined.B (idealRun U f (j+2))
      (3 * σ^(j+2) * if j = 0 then ‖f‖ else b) := by
  intro d hd v
  have hp : 0 ≤ σ := by linarith
  have hx : 0 ≤ (if j = 0 then ‖f‖ else b) := by split <;> first | exact hb | exact norm_nonneg _
  by_cases db : d ≤ B
  · have h := Refined.refined_ideal root root_primitive (fun j => (U j).u)
      (fun j => (U j).cap) (asNat f) (amps U f) rfl (fun _ => rfl)
      hb (norm_nonneg f) hs (hm.imp_right noMass.nat_zero) hf.as_nat (asNat_power f) j d hd
    have := NeZero.mk hd.ne'
    rw [amps_eq U f (j+1) d hd db,phaseRow,norm_mul,phase_norm,one_mul]
    exact h.trans (le_of_eq (by ring))
  · rw [row_out (idealRun U f (j+2)) (fun h => db (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
    exact mul_nonneg (div_nonneg (Refined.B_nonneg _) (by positivity)) (by positivity)

theorem ideal_range (U : ℕ → Ideal T) (f : Space B) (j : ℕ) :
    bounded (0.05*T) (idealRun U f (j+1)) := by
  intro d he
  obtain ⟨hd,hb⟩ := row_iff _ _ he
  by_contra! ht
  apply he
  rw [amps_eq U f j d hd hb,amps_value U f j d hd ht]
  funext x
  simp [phaseRow]

end

end Paper
end PierceResidues
