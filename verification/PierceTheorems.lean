module

public import PierceFirst

/-!
# Mean length of finite Pierce expansions at a fixed denominator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


/-- Theorem 1.2. The joint cell and gcd comparison on the full and
coprime grids, including termination and the joint starting gcd. -/
theorem comparison : Comparison := comparison_of_initial initial_estimate

/-- Theorem 1.1. Both means and the entire range of the lower tail. -/
theorem main : Main := main_of_comparison comparison

/-- The bound on the original Erdős–Shallit average, with the definition
of the mean expanded down to the integer recursion. -/
theorem uniform_mean :
    ∀ᶠ N : ℕ in atTop,
      log N / (100 * log (log N)) ≤ (∑ m ∈ Icc 1 N, (len N m : ℝ)) / N := by
  obtain ⟨_,_,_,_,h⟩ := main
  exact h.mono fun _ hN => hN.1

/-- The corresponding average restricted to coprime starts. -/
theorem coprime_mean :
    ∀ᶠ N : ℕ in atTop,
      log N / (100 * log (log N)) ≤ Qcoprime N := by
  obtain ⟨_,_,_,_,h⟩ := main
  exact h.mono fun _ hN => hN.2.1


end

end Paper
end PierceResidues
