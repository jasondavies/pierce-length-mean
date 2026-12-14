module

public import PierceJoined

/-!
# Comparison with the positive word sum on the joined interval
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i k : ℕ}

theorem split_word (ha : A ≤ Y) (hc : Y ≤ C) (hu : u ∈ words A C) :
    ∃ x ∈ words A Y, ∃ y ∈ words Y C, u = x ∪ y := by
  refine ⟨u ∩ Ico A Y,mem_words.mpr inter_subset_right,u ∩ Ico Y C,mem_words.mpr inter_subset_right,?_⟩
  rw [← inter_union_distrib_left,Ico_union_Ico_eq_Ico ha hc,inter_eq_left.mpr (mem_words.mp hu)]

namespace Window

variable (U W : Window ξ T) (h : U.C = W.A)

theorem chosen_prod (hu : u ∈ words W.A R) (hc : R ≤ W.C) (h : W.chosen R j n u) :
    product u ≤ W.C^j := by
  rw [← h.1.1]
  exact (product_le (words_sub W.pos hu)).trans (Nat.pow_le_pow_left hc _)

theorem joined_test (hn : 0 < n) (hr : W.A ≤ R) (hc : R ≤ W.C) (hu : u ∈ words U.A R)
    (hp : combineTests W.A (U.chosen U.C k) (W.chosen R i) n u) :
    (U.joined W h).chosen R (k+i) n u := by
  obtain ⟨x,hx,y,hy,rfl⟩ := split_word (U.order.trans h.le) hr hu
  rw [separate_tests hx hy] at hp
  obtain ⟨⟨⟨hk,hs⟩,h1⟩,⟨⟨hi,ht⟩,h2⟩⟩ := hp
  exact ⟨⟨by rw [card_union_of_disjoint (adjacent_disjoint hx hy),hk,hi],
    U.joined_sparse W h hs ht hr hc⟩,(caps_union ξ T hn hx hy).mpr ⟨h1,h2⟩⟩

def prefixState (U : Window ξ T) (ω : Weight N) (q : ℕ → ℂ) (hn : 0 < n) (B k : ℕ) :=
  batch n B q ω U.A U.C (U.chosen U.C k) (initialState hn B)

include h in
theorem joined_row (ω : Weight N) {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) (hw : W.tint q)
    (hn : 0 < n) (hb : W.C^(k+i) ≤ B) (r : Div n) (R : ℕ) :
    ‖W.frame ω (U.prefixState ω q hn B k) i r R‖ ≤
      peak W.C ((U.joined W h).frame (trivialWeight N) (initialState hn B) (k+i) r) := by
  by_cases hc : R ≤ W.C
  · by_cases hr : W.A ≤ R
    · refine le_trans ?_ (peak_bound _ hc)
      let V := U.joined W h
      have ht : V.A ≤ R := U.order.trans (h.le.trans hr)
      change ‖sliceAt _ R r‖ ≤ ‖sliceAt _ R r‖
      rw [W.frame_value ω hw _ i hr hc,V.frame_value _ (U.joined_tint W h) _ (k+i) ht hc]
      have he : U.prefixState ω q hn B k =
          batch n B q ω U.A W.A (U.chosen U.C k) (initialState hn B) :=
        congrArg (fun C => batch n B q ω U.A C (U.chosen U.C k) (initialState hn B)) h
      rw [he,batch_joint _ _ _ U.pos (U.order.trans h.le) hr]
      exact batch_mono hn U.pos ω hq (fun _ hu => U.joined_test W h hn hr hc hu)
        (fun u hu hp => (V.chosen_prod hu hc hp).trans hb) _
    have hz : ∀ t, W.frame ω (U.prefixState ω q hn B k) i t R = 0 := by
      intro t
      cases i with
      | zero => simp [frame,init,hr]
      | succ i =>
        have h0 : W.useAt R = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
          hr ((W.use_sub ha).1.trans ((W.start_le _).trans (W.mem_use ha).2.1.le))
        simp [frame,advance,move_eq,h0]
    rw [hz,norm_zero]
    exact peak_pos ..
  rw [W.frame_out _ _ _ _ (not_le.mp hc),norm_zero]
  exact peak_pos ..

end Window


end

end Paper
end PierceResidues
