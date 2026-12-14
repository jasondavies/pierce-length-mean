module

public import PierceCharLimit
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The normal limit for the number of digits below a growing cutoff
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

variable {s : Finset ℕ}

/-- The empirical distribution of the centered and scaled count on
a finite set of starting numerators. -/
def empiricalCount (N X : ℕ) (s : Finset ℕ) : Measure ℝ :=
  ∑ m ∈ s, ENNReal.ofReal (1/(s.card:ℝ)) •
    Measure.dirac (normalCount X (digits N X m).card)

theorem empirical_probability (hp : 0 < (s.card:ℝ)) (N X : ℕ) :
    IsProbabilityMeasure (empiricalCount N X s) := by
  constructor
  rw [empiricalCount,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_one,ENNReal.ofReal_natCast,mul_one_div,
    ENNReal.div_self (by exact_mod_cast (Nat.cast_pos.mp hp).ne') (by simp)]

/-- The value at the empty grid is immaterial for the limit. -/
def countDistribution (N X : ℕ) (s : Finset ℕ) : ProbabilityMeasure ℝ :=
  if hp : 0 < (s.card:ℝ) then ⟨empiricalCount N X s,empirical_probability hp N X⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem countDistribution_eq (hp : 0 < (s.card:ℝ)) (N X : ℕ) :
    (countDistribution N X s : Measure ℝ) = empiricalCount N X s := by
  simp [countDistribution,hp]

theorem empirical_char (hp : 0 < (s.card:ℝ)) (N X : ℕ) (t : ℝ) :
    charFun (countDistribution N X s : Measure ℝ) t = gridChar N X s t := by
  rw [countDistribution_eq hp,charFun_apply_real,empiricalCount,integral_finsetSum_measure]
  · refine sum_congr rfl fun m _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
    simp only [sampleCount,cisReal,Complex.ofReal_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

def standardNormal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

/-- Formula (1.3), in the topology of convergence in distribution. -/
theorem normal_limit {d x : ℕ → ℕ} {s : ℕ → Finset ℕ} (hd : Tendsto d atTop atTop)
    (hx : Tendsto x atTop atTop)
    (hg : ∀ᶠ i in atTop, cutoffRange (d i) (x i) ∧ Grid (d i) (s i)) :
    Tendsto (fun i => countDistribution (d i) (x i) (s i)) atTop (𝓝 standardNormal) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  have h : charFun (standardNormal : Measure ℝ) t = Complex.exp (-(t:ℂ)^2/2) := by
    change charFun (gaussianReal 0 1) t = _
    rw [charFun_gaussianReal]
    simp [neg_div]
  rw [h]
  refine (grid_limit hd hx hg t).congr' ?_
  filter_upwards [hg,hd.eventually (eventually_ge_atTop 1)] with i h1 h2
  exact (empirical_char (h1.2.pos h2) _ _ t).symm


end

end Paper
end PierceResidues
