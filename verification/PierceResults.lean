module

public import PierceAtomLaws
public import PierceDiagonalSum
public import PierceDivisorPowers
public import PierceFixedTilt
public import PierceGridAtom
public import PierceLastEnergy
public import PierceLifts
public import PierceLocalRates
public import PierceMeanMargin
public import PierceMertens
public import PierceNormal
public import PierceNormalization
public import PierceOverlap
public import PierceSelections
public import PierceSharpOrdered
public import PierceSignedPull
public import PierceSimultaneous
public import PierceTailScales
public import PierceWeightedComparison
public import PierceWordEscape

/-!
# Theorems 1.1 and 1.2 with the averages and atom distances displayed

Importing this file also brings all the supporting results into scope.
The guide in README.md lists the declarations in manuscript order.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {s : Finset ℕ}

/-- The last digit is read from the full expansion at this denominator. -/
theorem termination_frequency (hx : 1 ≤ X) (hs : Grid N s) :
    terminated N X s = (↑(s.filter (fun m => lastDigit N m < X)).card:ℝ) / s.card := by
  rw [terminated,avg,← sum_boole]
  refine congrArg (· / (s.card:ℝ)) (sum_congr rfl fun m hm => ?_)
  simp only [lastDigit_iff hx (hs.sub hm)]

/-- Theorem 1.2 with the independent Bernoulli probabilities, the cell
inequalities, the last digit and the sum of absolute atom differences. -/
theorem comparison_explicit :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 2 ≤ X → (X:ℝ) ≤ exp (log N/(96*log (log N))) →
      let E := K * exp (-c*log N/log X)
      (∀ s : Finset ℕ, s = Icc 1 N ∨ s = (Icc 1 N).filter (Nat.Coprime N) →
        gridDistance N D X s ≤ E ∧
        (↑(s.filter (fun m => lastDigit N m < X)).card:ℝ)/s.card ≤ E) ∧
      jointDistance N D X ≤ E := by
  obtain ⟨D,hd,c,K,hc,hk,h⟩ := comparison
  refine ⟨D,hd,c,K,hc,hk,?_⟩
  filter_upwards [h] with N hN X hx ht
  have hp : 1 ≤ X := by omega
  obtain ⟨hl,hj⟩ := hN X ⟨hx,(log_le_iff_le_exp (by positivity)).mpr ht⟩
  simp only [mul_div_assoc]
  refine ⟨fun s hs => ?_,(jointDistance_iff hd hp).mpr hj⟩
  rw [gridDistance_iff hd hp hs,← termination_frequency hp hs]
  exact hl s hs

/-- Theorem 1.1 with the same range, constants and grids for both
conclusions. The definition of len is the recursion in PierceWords. -/
theorem mean_and_tail :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s : Finset ℕ, s = Icc 1 N ∨ s = (Icc 1 N).filter (Nat.Coprime N) →
      log N/(100*log (log N)) ≤ (∑ m ∈ s, (len N m:ℝ)) / s.card ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ log N/(100*log (log N)) →
        (↑(s.filter fun m => len N m ≤ j).card:ℝ) / s.card ≤ K * exp (-c*log N/j) := by
  obtain ⟨c,K,hc,hk,h⟩ := main
  refine ⟨c,K,hc,hk,?_⟩
  filter_upwards [h] with N hN s hs
  refine ⟨?_,fun j hj he => ?_⟩
  · rcases hs with rfl|rfl
    · exact hN.1.trans_eq (Q_eq N)
    · exact hN.2.1
  rw [mul_div_assoc]
  exact hN.2.2 s hs j hj he

end

end Paper
end PierceResidues
