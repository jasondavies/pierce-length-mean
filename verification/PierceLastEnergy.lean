module

public import PierceRowFamily

/-!
# The two sums of last-digit squares in the proof of Lemma 3.4
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

namespace Window

variable (W : Window ξ T) (c b : Blocks) (F : ℕ → Space B)
variable {β : ℝ}

/-- Equation (3.11), without normalising either input. -/
theorem last_squares (s : Scale ξ T) (hb : log B ≤ T^50) (R : ℕ) :
    ∑ a ∈ W.useAt R, ∑ d ∈ Icc 1 B, powerRow (W.lastRow c b F R a d) ≤
      growth T (60*ξ) * (peak W.C F)^2 := by
  let E := growth T (60*ξ) * (peak W.C F)^2
  let G := fun a (_ : Unit) => row (W.average c W.plus F (W.start a))
  have hf (a : ℕ) (_ : a ∈ W.useAt R) :
      ∑ m ∈ Icc 1 B, ∑ i ∈ ({()} : Finset Unit), powerRow (G a i m) ≤ E := by
    simp only [G,sum_singleton,power_total]
    have h := pow_le_pow_left₀ (norm_nonneg _) (W.average_bound c W.plus F s hb (W.start a)) 2
    rw [mul_pow,growth_pow,show (↑(2:ℕ):ℝ)*(30*ξ) = 60*ξ by push_cast; ring] at h
    exact h
  simpa only [sum_singleton,G,strike,lastRow,digitRow] using W.strike_family b R
    (mul_nonneg (growth_pos ..).le (sq_nonneg _)) (fun _ => ({()} : Finset Unit)) G hf

def partInput (a k m : ℕ) := W.averagePart c W.plus F (W.start a) m k

theorem last_split (R a : ℕ) (hd : 0 < d) (hb : d ≤ B) :
    ∑ k ∈ Packet.channels (ξ := ξ) (T := T) (source a d),
      W.strike b R a (W.partInput c F a k) d = W.lastRow c b F R a d := by
  simp only [strike,partInput,← smul_sum,← kick_sum]
  rw [W.average_parts c W.plus F _ (source_pos a hd) ((source_le ..).trans hb)]
  rfl

theorem split_squares (s : Scale ξ T) (R : ℕ) :
    ∑ a ∈ W.useAt R, ∑ d ∈ Icc 1 B,
      ∑ k ∈ Packet.channels (ξ := ξ) (T := T) (source a d),
        powerRow (W.strike b R a (W.partInput c F a k) d) ≤
      growth T (5*gamma ξ) * (peak W.C F)^2 :=
  W.strike_family b R (mul_nonneg (growth_pos ..).le (sq_nonneg _))
    (Packet.channels (ξ := ξ) (T := T)) (W.partInput c F)
      (fun a _ => W.average_energy c W.plus F s (W.start a))

def projectedInput (a : ℕ) (q : ℚ) (D m : ℕ) :=
  sliceRow D (residueIndex q D) (row (W.average c W.plus F (W.start a)) m)

theorem projected_squares_one (s : Scale ξ T) (hb : log B ≤ T^50)
    (hl : 0.02 ≤ β) (ht : β ≤ 0.70) (R : ℕ) (q : ℚ) :
    ∑ a ∈ W.useAt R, ∑ d ∈ Icc 1 B, ∑ D ∈ rationalTargets ξ T β q (source a d),
      powerRow (W.strike b R a (W.projectedInput c F a q D) d) ≤
        growth T (-β/3) * (peak W.C F)^2 :=
  W.strike_family b R (mul_nonneg (growth_pos ..).le (sq_nonneg _))
    (rationalTargets ξ T β q) (fun a => W.projectedInput c F a q)
      (fun a _ => W.average_projection c W.plus F s hb hl ht q (W.start a))

/-- Equation (3.12), with arbitrary rational phases before the last step. -/
theorem projected_squares (s : Scale ξ T) (hb : log B ≤ T^50)
    (hl : 0.02 ≤ β) (ht : β ≤ 0.70) (R : ℕ) (S : Finset ℚ) :
    ∑ a ∈ W.useAt R, ∑ d ∈ Icc 1 B, ∑ q ∈ S, ∑ D ∈ rationalTargets ξ T β q (source a d),
      powerRow (W.strike b R a (W.projectedInput c F a q D) d) ≤
        S.card * exp (-β*T/3) * (peak W.C F)^2 := by
  simp_rw [sum_comm (s := Icc 1 B) (t := S)]
  rw [sum_comm, mul_assoc,show -β*T/3 = -β/3*T by ring]
  simpa only [nsmul_eq_mul,growth] using sum_le_card_nsmul S _ _
    (fun q _ => W.projected_squares_one c b F s hb hl ht R q)

end Window

end

end Paper
end PierceResidues
