module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pierce expansions with a fixed denominator: definitions

For integers `1 ≤ b ≤ a` the Pierce expansion of `b / a` is computed by the remainder chain
`m₀ = b`, `m_{i+1} = a mod m_i` (0-indexed here), with digits `q_i = ⌊a / m_i⌋`.
`len a b` is the number of positive terms, the paper's `L(b, a)`.
-/

@[expose] public section

namespace PierceLengthMean

/-- The remainder chain `m₀ = b`, `m_{i+1} = a mod m_i`. Only indices `i < len a b` matter
(after reaching `0` the chain continues with `a mod 0 = a`). -/
def rem (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => a % rem a b i

/-- The `i`-th Pierce digit `⌊a / m_i⌋` (0-indexed). -/
def digit (a b i : ℕ) : ℕ := a / rem a b i

/-- `len a b = L(b, a)`: the number of positive terms of the remainder chain started at `b`. -/
def len (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => len a (a % (m + 1)) + 1
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The first `k` digits of `b / a`. -/
def pre (a b k : ℕ) : List ℕ := (List.range k).map (digit a b)

/-- Convergent denominators `Q_0 = 1`, `Q_{i+1} = q_i Q_i` of a digit sequence `q`. -/
def cQ (q : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => q i * cQ q i

/-- Convergent numerators `P_0 = 0`, `P_{i+1} = q_i P_i + (-1)^i` of a digit sequence `q`. -/
def cP (q : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => q i * cP q i + (-1) ^ i

/-- Erdős–Shallit's mean length `Q(a) = (1/a) ∑_{b=1}^{a} L(b, a)`. -/
noncomputable def meanLen (a : ℕ) : ℝ := (∑ b ∈ Finset.Icc 1 a, (len a b : ℝ)) / a

/-- The numerators `1 ≤ b ≤ a` coprime to `a`. -/
def coprimeNums (a : ℕ) : Finset ℕ := (Finset.Icc 1 a).filter (Nat.Coprime a)

/-- Mean length over numerators coprime to `a`. -/
noncomputable def meanLenCoprime (a : ℕ) : ℝ :=
  (∑ b ∈ coprimeNums a, (len a b : ℝ)) / (coprimeNums a).card

/-- Digit occupancy: the number of `1 ≤ b ≤ a` such that `r` is a Pierce digit of `b / a`. -/
def occ (a r : ℕ) : ℕ :=
  ((Finset.Icc 1 a).filter fun b => ∃ i < len a b, digit a b i = r).card

end PierceLengthMean
