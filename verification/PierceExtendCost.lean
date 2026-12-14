module

public import PierceSeedCost

/-!
# Distributing a common budget over two consecutive scales
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {F : Toll} {E : ℝ} {z : ℕ → ℂ}

namespace Tiling

variable (P : Tiling D ξ T A C)

def splitCost (F : Toll) (E : ℝ) (j : ℕ) (p : ℕ × ℕ) : Gate :=
  combineTests A (atCount (under F (E-T*(p.2:ℝ))) p.1)
    (atCount (P.exactScore p.2) (j-p.1))

theorem cost_unique (F : Toll) (E : ℝ) (j n : ℕ) :
    UniquePart (range (j+1) ×ˢ range (j+1)) (P.splitCost F E j)
      (atCount (under (joinToll A F P.toll) E) j) n 1 C := by
  intro m hm _ w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := word_parts P.pos P.order hw
  have hd := adjacent_disjoint hu hv
  have hr := (P.score_info (after_pos hm u) hv).2
  simp only [splitCost,separate_tests hu hv,atCount,exactScore,under,join_value _ _ _ hu hv,
    card_union_of_disjoint hd,toll,mem_product,mem_range]
  constructor
  · rintro ⟨i,k⟩ ⟨hi,_⟩ ⟨⟨h1,h2⟩,h3,h4⟩
    simp only at h1 h2 h3 h4 hi
    rw [h4]
    exact ⟨by omega,(le_sub_iff_add_le.mp h2)⟩
  rintro ⟨h1,h2⟩
  refine ⟨(u.card,P.score (after m u) v),⟨⟨?_,?_⟩,⟨rfl,le_sub_iff_add_le.mpr h2⟩,?_,rfl⟩,?_⟩
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · rintro ⟨i,k⟩ ⟨_,⟨h,_⟩,_,g⟩
    exact Prod.ext h.symm g.symm

end Tiling

def Controlled (N D n B R : ℕ) (t : ℝ) (F : Toll) :=
  ∀ (hn : 0 < n) (ω : Weight N) (z : ℕ → ℂ), (∀ i, ‖z i‖ = 1) →
    ∀ (j : ℕ), (j:ℝ) ≤ 1.30*t → R^j ≤ B → ∀ E,
    volume (batch n B (shade D z) ω 1 R (atCount (under F E) j) (initialState hn B)) ≤
      exp (E + 0.000000001 * log R)

theorem seed_controlled (N D n B : ℕ) (t : ℝ) (hR : 0 < R) :
    Controlled N D n B R t (seedCost R) := by
  intro hn ω z hz j _ ht E
  exact (seed_price hn hR (shade_le hz D) ω ht E).trans
    (exp_le_exp.mpr (by linarith [log_natCast_nonneg R]))

theorem controlled_support (hn : 0 < n) (ω : Weight N) (q : ℕ → ℂ) (P : Gate)
    (hle : A ≤ C) (j : ℕ) :
    Carried (C^j) (batch n B q ω 1 A (atCount P j) (initialState hn B)) := by
  have h : Carried 1 (initialState hn B) := initial_support hn B
  simpa only [one_mul] using h.group Nat.zero_lt_one hle q ω P j

variable {t : ℝ} {p : ℕ × ℕ}

theorem Controlled.piece (h : Controlled N D n B A t F) (P : Tiling D ξ T A C)
    (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N) (hb : log B ≤ T^50)
    (ht : 1.30*t ≤ T^20) (ω : Weight N) (hz : ∀ i, ‖z i‖ = 1)
    (hj : (j:ℝ) ≤ 1.30*t) (hc : C^j ≤ B) (hp : p ∈ range (j+1) ×ˢ range (j+1)) (E : ℝ) :
    volume (batch n B (shade D z) ω 1 C (P.splitCost F E j p) (initialState hn B)) ≤
      exp (100*ξ*T + E + 0.000000001 * log A) := by
  have h1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp).1)
  have h2 : (↑(j-p.1:ℕ):ℝ) ≤ T^20 :=
    (Nat.cast_le.mpr (Nat.sub_le ..)).trans (hj.trans ht)
  have h3 : C^p.1 * C^(j-p.1) ≤ B := by rw [← pow_add,Nat.add_sub_of_le h1]; exact hc
  have h4 : A^p.1 ≤ B := (Nat.pow_le_pow_left P.order _).trans (pow_inside (P.pos.trans_le P.order) h1 hc)
  rw [Tiling.splitCost,← batch_joint _ _ _ Nat.zero_lt_one P.pos P.order]
  refine (P.control hz s hn hd ω hb p.2 (controlled_support hn _ _ _ P.order p.1) h3 h2).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h hn ω z hz p.1
    ((Nat.cast_le.mpr h1).trans hj) h4 _) (runPrice_pos ..).le) (le_of_eq ?_)
  rw [runPrice,← exp_add]
  ring_nf

theorem Controlled.extend (h : Controlled N D n B A t F) (P : Tiling D ξ T A C)
    (s : OrderScale N ξ T) (hd : n ∣ N) (hb : log B ≤ T^50)
    (ht : 1.30*t ≤ T^20) (hA : log A ≤ 0.92*T) (hC : log C = T) :
    Controlled N D n B C t (joinToll A F P.toll) := by
  intro hn ω z hz j hj hc E
  refine ((P.cost_unique F E j n).bound (initialState hn B) (shade D z) ω).trans ?_
  refine le_trans (sum_le_sum fun p hp => h.piece P s hn hd hb ht ω hz hj hc hp E) ?_
  rw [sum_const,nsmul_eq_mul,card_product,card_range,Nat.cast_mul,Nat.cast_add_one,← sq]
  refine le_trans (mul_le_mul_of_nonneg_right (s.count_choices (hj.trans ht)) (exp_pos _).le) ?_
  rw [growth,← exp_add,exp_le_exp,hC]
  have hg : gamma ξ + 100*ξ ≤ 0.00000000008 := by linarith [s.sizes.1,s.sizes.2,s.small]
  linarith [mul_le_mul_of_nonneg_right hg s.time.le]


end

end Paper
end PierceResidues
