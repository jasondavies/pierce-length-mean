module

public import PierceWindow

/-!
# Two expressions for a step at fixed removed divisor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

abbrev Mode := ℕ → ℕ → Prop
def whole : Mode := fun _ _ => True
abbrev States (n B : ℕ) := Div n → ℕ → Space B

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

def plus : Mode := fun a d => largeSign T (W.start a) a d
def minus : Mode := fun a d => ¬W.plus a d
def afterHigh : Mode := fun a d => W.minus a d ∧ high T (source a d)

end Window

namespace Edge

variable (e : Edge n ξ T) (ω : Weight N) (p : Mode)

def part (a d : ℕ) := if p a d then slotFactor ω e.den e.h d a else 0

theorem part_le (ha : 0 < a) (d : ℕ) : ‖e.part ω p a d‖ ≤ 1 := by
  unfold part
  split
  · exact slotFactor_norm _ _ _ _ ha
  · simp

theorem fits (J : Slot ξ T) : J.packet.fits (J.weighted (e.part ω p)) :=
  fun _ ha _ => J.weighted_norm (e.part_le _ _ (J.packet.positive ha) _)

theorem selection (a d : ℕ) (h : e.part ω p a d ≠ 0) :
    p a d ∧ stepFactor a e.src = e.h ∧ route e.den e.h d (a.gcd d) a := by
  unfold part at h
  split at h
  next hp =>
    have he : route e.den e.h d (a.gcd d) a := by
      by_contra hn
      exact h (slotFactor_zero ω rfl hn)
    exact ⟨hp,he.2.1,he⟩
  next => contradiction

end Edge

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

def scalar (R a d : ℕ) := W.pulse R a * e.part ω p a d

def single (R a : ℕ) (F : ℕ → Space B) := transport B a (W.scalar ω e p R a) (F (W.start a))

def move (R : ℕ) (F : ℕ → Space B) :=
  ∑ J ∈ W.ready R, W.coeff R J • J.packet.op B (J.weighted (e.part ω p)) (F J.Y)

def advance (F : States n B) (r : Div n) (R : ℕ) :=
  ∑ e : Edge n ξ T with e.dst = r, W.move ω e p R (F e.src)

theorem scalar_le (R a d : ℕ) : ‖W.scalar ω e p R a d‖ ≤ 1 / (R:ℝ) := by
  by_cases ha : a ∈ W.useAt R
  · rw [scalar,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (e.part_le ω p (W.mem_use ha).1 d)).trans
      (W.pulse_le ..)
  · simp only [scalar,pulse,ite_eq_right ha,zero_mul,norm_zero]; positivity

theorem single_out (ha : a ∉ W.useAt R) (F : ℕ → Space B) :
    W.single ω e p R a F = 0 := by
  apply space_ext
  intro d hd hb v
  rw [single,row_transport _ _ _ hd hb,row_zero,scalar,pulse,ite_eq_right ha,zero_mul,zero_mul]

theorem move_eq (R : ℕ) (F : ℕ → Space B) :
    W.move ω e p R F = ∑ a ∈ W.useAt R, W.single ω e p R a F := by
  have hh : (W.ready R : Set (Slot ξ T)).PairwiseDisjoint (fun J => J.packet.digits) :=
    fun _ hj _ hk hn => (W.disjoint R hj hk hn).mono (filter_subset ..) (filter_subset ..)
  rw [useAt,sum_biUnion hh]
  refine sum_congr rfl fun J hj => ?_
  rw [Packet.op,LinearMap.sum_apply,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  apply space_ext
  intro d hd hb v
  rw [single, W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1,
    row_smul,row_transport _ _ _ hd hb,row_transport _ _ _ hd hb,
    scalar,Slot.weighted,← W.coeff_eq hj ha]
  ring

theorem move_sum (R : ℕ) (F : ℕ → Space B) :
    W.move ω e p R F = ∑ a : Fin W.C, W.single ω e p R a F := by
  rw [move_eq, Fin.sum_univ_eq_sum_range (fun a => W.single ω e p R a F)]
  refine sum_subset ?_ (fun a _ h => W.single_out ω e p h F)
  intro a ha
  exact mem_range.mpr ((W.mem_use ha).2.1.trans_le (W.mem_use ha).2.2.1)

end Window


end

end Paper
end PierceResidues
