module

public import PierceConditions

/-!
# Off-diagonal energy for the actual ordered digit vectors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

open scoped ComplexConjugate

theorem inner_rows (f g : Space B) :
    inner ℂ f g = ∑ d ∈ Icc 1 B, pairing (row f d) (row g d) := by
  rw [PiLp.inner_apply, univ_eq_attach]
  simp only [pairing,row]
  rw [sum_sigma']
  change _ = ∑ i ∈ region B, conj (entry f i) * entry g i
  rw [← sum_attach (region B)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [entry,entry,dite_eq_left i.property,dite_eq_left i.property]
  simp [RCLike.inner_apply,mul_comm]

def offDiag (f g : ℕ → Space B) (a b : ℕ) : ℝ :=
  if a = b then 0 else ‖inner ℂ (f a) (g b)‖

theorem finite_cross (C : ℕ) (f g : ℕ → Space B) (s : Finset ℕ)
    (hs : s ⊆ range C) (hf : ∀ a ∉ s, f a = 0) (hg : ∀ a ∉ s, g a = 0) :
    Fourier.cross (fun a : Fin C => f a) (fun b : Fin C => g b) =
      ∑ a ∈ s, ∑ b ∈ s, offDiag f g a b := by
  unfold Fourier.cross
  have he (a : Fin C) :
      (∑ b ∈ univ.erase a, ‖inner ℂ (f a) (g b)‖) = ∑ b ∈ s, offDiag f g a b := by
    rw [sum_subset hs (f := offDiag f g a) (fun b _ h => by simp [offDiag,hg _ h]),
      ← Fin.sum_univ_eq_sum_range (offDiag f g a),← add_sum_erase _ _ (mem_univ a)]
    simp only [offDiag,ite_true,zero_add]
    exact sum_congr rfl fun b hb => (ite_eq_right
      (show a.val ≠ b.val from fun h => (mem_erase.mp hb).1 (Fin.ext h.symm))).symm
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ s, offDiag f g a b)]
  exact (sum_subset hs fun a _ h => sum_eq_zero fun b _ => by simp [offDiag,hf _ h]).symm

namespace Window

variable (W : Window ξ T) (ω : Weight N) (F : States n B)

def sent (i : Steps n ξ T) (r : ℕ) := W.move ω i.prev W.plus r (F i.src)
def lastDigit (R : ℕ) (i : Steps n ξ T) (a : ℕ) :=
  W.single ω i.last W.plus R a (W.sent ω F i)
def vectorAt (R : ℕ) (i : Steps n ξ T) (a : Fin W.C) := W.lastDigit ω F R i a.val
def penalty (i : Steps n ξ T) := growth T (-0.0005)*peak W.C (F i.src)

theorem penalty_pos (i : Steps n ξ T) : 0 ≤ W.penalty F i :=
  mul_nonneg (growth_pos ..).le (peak_pos ..)

theorem penalty_total (s : Scale ξ T) :
    ∑ i, W.penalty F i ≤ growth T (-0.0004) * budget W.C F := by
  rw [show W.penalty F = fun i : Steps n ξ T => growth T (-0.0005)*peak W.C (F i.src) by rfl,
    ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (steps_cost (fun r => peak_pos W.C (F r)))
    (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.sizes.2,s.small]))
    (budget_pos ..)

def leads (s : Scale ξ T) (hb : log B ≤ T^50) (i : Steps n ξ T)
    (hR : (W.useAt R).Nonempty) : Leads ξ T B R (peak W.C (F i.src)) where
  s := W.useAt R
  f a := W.sent ω F i (W.start a)
  z := W.scalar ω i.last W.plus R
  pos := by
    obtain ⟨a,h⟩ := hR
    exact (W.mem_use h).1.trans (W.mem_use h).2.1
  top := by
    obtain ⟨a,h⟩ := hR
    obtain ⟨ha,he,hh,_⟩ := W.mem_use h
    exact (log_le_log (Nat.cast_pos.mpr (ha.trans he)) (Nat.cast_le.mpr hh)).trans W.top
  sub := fun a h => mem_Icc.mpr ⟨(W.mem_use h).1,(W.mem_use h).2.1.le⟩
  prior := fun a _ => W.prior ω i.prev s hb _ _
  weight := fun a _ d _ => W.scalar_le ω i.last _ R a d
  last := by
    intro a ha d _ hz
    obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
    have hw := (i.last.selection ω W.plus a d (right_ne_zero_of_mul hz)).1
    rw [plus,W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1] at hw
    exact (J.packet.large_digit s ha hw).1

theorem last_row (s : Scale ξ T) (hb : log B ≤ T^50) (i : Steps n ξ T)
    (hR : (W.useAt R).Nonempty) (a : ℕ) (hd : d ∈ Icc 1 B) :
    row (W.lastDigit ω F R i a) d = (W.leads ω F s hb i hR).term a d :=
  transport_row _ _ _ (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

theorem different (s : Scale ξ T) (hb : log B ≤ T^50) (R : ℕ) (i k : Steps n ξ T) :
    Fourier.cross (W.vectorAt ω F R i) (W.vectorAt ω F R k) ≤ W.penalty F i * W.penalty F k := by
  unfold vectorAt
  rw [finite_cross W.C (W.lastDigit ω F R i) (W.lastDigit ω F R k) (W.useAt R)
    (fun _ ha => mem_range.mpr ((W.mem_use ha).2.1.trans_le (W.mem_use ha).2.2.1))
    (fun _ ha => W.single_out _ _ _ ha _) (fun _ ha => W.single_out _ _ _ ha _)]
  rcases (W.useAt R).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact mul_nonneg (W.penalty_pos ..) (W.penalty_pos ..)
  let L := W.leads ω F s hb i he
  let M := W.leads ω F s hb k he
  rw [penalty,penalty,mul_mul_mul_comm,growth_mul,show (-0.0005:ℝ)+(-0.0005) = -0.001 by norm_num]
  refine le_trans ?_ (L.distinct M s hb (peak_pos ..) (peak_pos ..))
  rw [sum_comm (s := Icc 1 B)]
  refine sum_le_sum (s := W.useAt R) fun a _ => ?_
  rw [sum_comm (s := Icc 1 B)]
  refine sum_le_sum (s := W.useAt R) fun b _ => ?_
  rw [offDiag]
  by_cases h : a = b
  · rw [ite_eq_left h]
    exact sum_nonneg fun _ _ => L.cross_nonneg M _ _ _
  rw [ite_eq_right h, inner_rows]
  refine (norm_sum_le ..).trans (sum_le_sum fun d hd => ?_)
  rw [W.last_row ω F s hb i he a hd,W.last_row ω F s hb k he b hd,Leads.cross,ite_eq_right h]

end Window


end

end Paper
end PierceResidues
