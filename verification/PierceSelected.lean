module

public import PierceOffDiag

/-!
# The unique removed factor for a fixed digit
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {V : Type*} [AddCommMonoid V]

def keepFactor (ξ T : ℝ) (a : ℕ) (r : Div n) : Bool :=
  decide (log (stepFactor a r) ≤ rho ξ*T)

theorem factor_mem (a : ℕ) (r : Div n) :
    stepFactor a r ∈ cuts ξ T r ↔ keepFactor ξ T a r = true := by
  simp [cuts,keepFactor,Nat.mem_divisors,stepFactor,
    show n/r.val = residual r by rfl,Nat.gcd_dvd_left,(residual_pos r).ne']

theorem selected_sum (ξ T : ℝ) (a : ℕ) (f : Div n → Div n → V) :
    (∑ e : Edge n ξ T, if stepFactor a e.src = e.h then f e.src e.dst else 0) =
      ∑ r, if keepFactor ξ T a r then f r (newIndex a r) else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  have he : (∑ i : ↥(cuts ξ T r),
      if stepFactor a r = i.val then f r (Edge.dst (ξ := ξ) (T := T) ⟨r,i⟩) else 0) =
      ∑ i : ↥(cuts ξ T r), if stepFactor a r = i.val then f r (newIndex a r) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    split
    next hi => rw [Edge.finish ⟨r,i⟩ hi]; rfl
    next => rfl
  refine he.trans ?_
  rw [sum_coe_sort _ (fun i : ℕ => if stepFactor a r = i then f r (newIndex a r) else 0),
    sum_ite_eq]
  simp only [factor_mem]

def dotState (F : States n B) (R : ℕ) (c : Div n → ℝ) : Space B := ∑ r, c r • F r R

theorem real_to_complex (c : ℝ) (f : Space B) : (c:ℂ) • f = c • f :=
  Complex.coe_smul ..

theorem dotState_atom (F : States n B) (R : ℕ) (t : Div n) :
    dotState F R (Ending.atom t) = F t R := by
  simp [dotState,Ending.atom,ite_smul]

theorem dotState_sub (F G : States n B) (R : ℕ) (c : Div n → ℝ) :
    dotState (F-G) R c = dotState F R c - dotState G R c := by
  simp only [dotState,Pi.sub_apply,smul_sub,sum_sub_distrib]

theorem dotState_bound (F : States n B) (c : Div n → ℝ) {C : ℕ} (hr : R ≤ C) :
    ‖dotState F R c‖ ≤ ∑ r, |c r| * peak C (F r) := by
  refine (norm_sum_le ..).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (peak_bound _ hr) (abs_nonneg _)

def selectVec (e : Edge n ξ T) (a : ℕ) (f : Space B) :=
  if stepFactor a e.src = e.h then f else 0

def transportedTest (F : States n B) (Y : ℕ → ℕ) (c : Div n → ℝ)
    (a : ℕ) (e : Edge n ξ T) := selectVec e a (c e.dst • F e.src (Y a))

def weightedState (F : States n B) (ξ T : ℝ) (Y : ℕ → ℕ) (c : Div n → ℝ)
    {C : ℕ} (e : Fin C × Fin n) :=
  dotState F (Y e.1) (fun r => accepted (keepFactor ξ T) e r * c (newIndex e.1 r))

theorem weightedState_eq (F : States n B) (Y : ℕ → ℕ) (c : Div n → ℝ) {C : ℕ}
    (q : Fin C × Fin n) :
    weightedState F ξ T Y c q =
    ∑ e : Edge n ξ T, (mult e.h q.2:ℂ) • transportedTest F Y c q.1 e := by
  have he := selected_sum ξ T q.1 (fun r t : Div n =>
    mult (stepFactor q.1 r) q.2 • c t • F r (Y q.1))
  refine Eq.trans ?_ (he.symm.trans ?_)
  · simp [weightedState,dotState,accepted,ite_mul,mul_smul,ite_smul]
  · refine sum_congr rfl fun e _ => ?_
    rw [transportedTest,selectVec,real_to_complex]
    split
    next h => rw [h]
    next => rw [smul_zero]


end

end Paper
end PierceResidues
