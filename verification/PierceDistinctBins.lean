module

public import PierceOrderedBins

/-!
# Distinct last digits for arbitrary pairs of ordered averages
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

/-- The term w_{a,d} in (3.10), after two large-gcd steps. -/
def lastRow (R a d : ℕ) :=
  W.digitRow b W.plus (W.average c W.plus F) R a d

theorem lastRow_sum (R : ℕ) (hd : 0 < d) (hb : d ≤ B) :
    ∑ a ∈ W.useAt R, W.lastRow c b F R a d =
      row (W.average b W.plus (W.average c W.plus F) R) d :=
  (W.average_row b W.plus _ _ hd hb).symm

def largeTerms (s : Scale ξ T) (hb : log B ≤ T^50) (hr : W.A ≤ R) (ht : R ≤ W.C) :
    Leads ξ T B R (peak W.C F) where
  s := W.useAt R
  f a := W.average c W.plus F (W.start a)
  z := W.digitScalar b W.plus R
  pos := W.pos.trans_le hr
  top := (log_le_log (Nat.cast_pos.mpr (W.pos.trans_le hr)) (Nat.cast_le.mpr ht)).trans W.top
  sub := fun a h => mem_Icc.mpr ⟨(W.mem_use h).1,(W.mem_use h).2.1.le⟩
  prior := fun a _ => W.average_prior c F s hb _
  weight := by
    intro a _ d _
    rw [digitScalar,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b.select_le W.plus a d)).trans
      (W.pulse_le ..)
  last := by
    intro a ha d _ hz
    obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
    have hw := b.selected W.plus a d (right_ne_zero_of_mul hz)
    rw [plus,W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1] at hw
    exact (J.packet.large_digit s ha hw).1

end Window

/-- Lemma 3.4. The bins, cutoff, block deletions, multipliers and input
are independent choices on the two sides of the pairing. -/
theorem distinct_last_digits (hξ : Tiny ξ) :
    ∀ᶠ T : ℝ in atTop, ∀ B : ℕ, log B ≤ T^50 →
    ∀ W U : Window ξ T, ∀ R S : ℕ, W.A ≤ R → R ≤ W.C → U.A ≤ S → S ≤ U.C →
    ∀ c b c' b' : Blocks, ∀ F G : ℕ → Space B,
      ∑ d ∈ Icc 1 B, ∑ a ∈ W.useAt R, ∑ a' ∈ U.useAt S,
        (if a = a' then 0 else
          ‖pairing (W.lastRow c b F R a d) (U.lastRow c' b' G S a' d)‖) ≤
        exp (-0.001*T) * (peak W.C F * peak U.C G) := by
  filter_upwards [scale_eventually hξ] with T h B hb W U R S h1 h2 h3 h4 c b c' b' F G
  exact (W.largeTerms c b F h hb h1 h2).distinct (U.largeTerms c' b' G h hb h3 h4) h hb
    (peak_pos ..) (peak_pos ..)

end

end Paper
end PierceResidues
