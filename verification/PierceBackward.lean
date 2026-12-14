module

public import PierceLift

/-!
# An inverse rank estimate at fixed removed factors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ι : Type*} {n R A a j : ℕ} {y : ℤ} {u l : List ℕ}
  {s : Finset ι} {w : ι → List ℕ} {x : ι → ℤ}

theorem removal_den (hn : 0 < n) (h : removals n u = l) :
    denominator n u.prod = n / l.prod := by rw [← h, removals_prod hn]; rfl

theorem rank_sum (hn : 0 < n) (hr : 1 ≤ R) (hi : Set.InjOn w s)
    (hs : ∀ i ∈ s, Valid 1 R (w i) ∧ removals n (w i) = l ∧ evolve n (x i) (w i) = y) :
    ∑ i ∈ s, 1 / (divisorCost (w i) * charge n (x i) (w i)) ≤
      (1 + log R)^l.length := by
  induction l using List.reverseRecOn generalizing s w y with
  | nil =>
    have h : ∀ i ∈ s, w i = [] := by
      intro i h
      apply List.length_eq_zero_iff.mp
      rw [← removals_length n, (hs i h).2.1]
      rfl
    have hc : s.card ≤ 1 := card_le_one.mpr fun i hi' k hk =>
      hi hi' hk ((h i hi').trans (h k hk).symm)
    rw [sum_congr rfl (fun i hi' => show 1 / (divisorCost (w i) * charge n (x i) (w i)) =
      (1:ℝ) by rw [h i hi']; simp [divisorCost, charge])]
    simpa using (Nat.cast_le (α := ℝ)).mpr hc
  | append_singleton l g ih =>
    let v (i : ι) := (w i).dropLast
    let a (i : ι) := (w i).getLast?.getD 0
    have split : ∀ i ∈ s, w i = v i ++ [a i] := by
      intro i hi'
      have h : w i ≠ [] := by
        intro h
        have hh := (hs i hi').2.1
        simp [h, removals] at hh
      simp only [a, v, List.getLast?_eq_some_getLast h, Option.getD_some, List.dropLast_append_getLast]
    let m := n / l.prod
    let b (i : ι) := period m (a i)
    let t (i : ι) := evolve n (x i) (v i)
    have prop : ∀ i ∈ s, Valid 1 R (v i) ∧ 0 < a i ∧ a i ≤ R ∧ removals n (v i) = l ∧
        denominator n (v i).prod = m ∧ Nat.gcd m (a i) = g ∧
        denominator m (a i) = m/g ∧ update m (a i) (t i) = y := by
      intro i hi'
      obtain ⟨hv, hg, hy⟩ := hs i hi'
      rw [split i hi'] at hv hg hy
      rw [snoc_removals hn, List.append_singleton_inj] at hg
      have hd := removal_den hn hg.1
      rw [snoc_evolve hn, hd] at hy
      rw [hd] at hg
      obtain ⟨h1,h2,h3⟩ := valid_drop hv
      exact ⟨h1, h2, h3.le, hg.1, hd, hg.2, by rw [denominator, show Nat.gcd m (a i) = g
        from hg.2], hy⟩
    let T := rivals (m/g) R y
    have mp : ∀ i ∈ s, b i ∈ T := by
      intro i hi'
      obtain ⟨_, hp, hq, _, hd, _, he, hy⟩ := prop i hi'
      have hm : 0 < m := hd ▸ den_pos hn _
      unfold T
      rw [← hy, ← he]
      exact true_rival hm hp hq (t i)
    have bp : ∀ i ∈ s, g * b i = a i := by
      intro i hi'
      rw [← (prop i hi').2.2.2.2.2.1]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    rw [← sum_fiberwise_of_maps_to mp, List.length_append, List.length_singleton, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (positions_bound hr
      (show T ⊆ Icc 1 R from filter_subset ..)) (by have := log_natCast_nonneg R; positivity))
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    let s' := s.filter (fun i => b i = z)
    have sub : s' ⊆ s := filter_subset ..
    have iz : ∀ i ∈ s', a i = g * z := by
      intro i hi'
      rw [← (mem_filter.mp hi').2, bp i (sub hi')]
    have iv : Set.InjOn v s' := by
      intro i hi' j hj h
      refine hi (sub hi') (sub hj) ?_
      rw [split _ (sub hi'), split _ (sub hj), h, iz _ hi', iz _ hj]
    have hzp : 0 < z := (mem_Icc.mp (mem_filter.mp hz).1).1
    have hv : ∀ i ∈ s', Valid 1 R (v i) ∧ removals n (v i) = l ∧
        evolve n (x i) (v i) = ((m/g:ℕ) - y) / z := by
      intro i hi'
      obtain ⟨h1, _, _, h2, _, _, he, hy⟩ := prop i (sub hi')
      refine ⟨h1, h2, ?_⟩
      change t i = _
      have eb : period m (a i) = z := (mem_filter.mp hi').2
      rw [← hy, update, he, eb, sub_sub_cancel, Int.mul_ediv_cancel_left _ (by omega)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih iv hv) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i h => ?_
    obtain ⟨_, hp, _, _, hd, _, he, hy⟩ := prop i (sub h)
    have r := rivals_bound (n := m) hp R (t i)
    rw [hy, he, show period m (a i) = z from (mem_filter.mp h).2] at r
    rw [split i (sub h), snoc_charge hn, hd]
    change 1 / (divisorCost (v i ++ [a i]) * (charge n (x i) (v i) *
      (#(choices m (a i) (t i)):ℝ))) ≤ _
    have h1 : divisorCost (v i ++ [a i]) = divisorCost (v i) * tau (a i) := by
      unfold divisorCost
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    rw [h1, mul_mul_mul_comm, one_div, mul_inv, one_div, one_div]
    have h2 : 0 ≤ divisorCost (v i) := by
      unfold divisorCost
      exact List.prod_nonneg fun z hz => by
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
        exact Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by exact_mod_cast position_pos hz) r)
      (inv_nonneg.mpr (mul_nonneg h2 (charge_pos _ _ (prop i (sub h)).1 le_rfl).le))

end

end Paper
end PierceResidues
