module

public import PierceSparse

/-!
# Partitioning selected words and splitting their weights
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

theorem last_inj {a b : ℕ} (hu : ∀ d ∈ u, d < a) (hv : ∀ d ∈ v, d < b)
    (h : u ∪ {a} = v ∪ {b}) : a = b ∧ u = v := by
  have ha : a ∈ v ∪ {b} := h ▸ (show a ∈ u ∪ {a} by simp)
  have hb : b ∈ u ∪ {a} := h.symm ▸ (show b ∈ v ∪ {b} by simp)
  have hp : a ≤ b := (mem_union.mp ha).elim (fun ha => (hv _ ha).le)
    (fun h => (mem_singleton.mp h).le)
  have hq : b ≤ a := (mem_union.mp hb).elim (fun hb => (hu _ hb).le)
    (fun h => (mem_singleton.mp h).le)
  obtain rfl := hp.antisymm hq
  refine ⟨rfl,?_⟩
  have he := congrArg (fun s : Finset ℕ => s.erase a) h
  simpa only [union_singleton,erase_insert (show a ∉ u from fun hx => (hu _ hx).false),
    erase_insert (show a ∉ v from fun hx => (hv _ hx).false)] using he

namespace Window

variable (W : Window ξ T) (ω : Weight N) {q : ℕ → ℂ}

theorem list_sum {V : Type*} [AddCommMonoid V] (R j : ℕ) (f : Finset ℕ → V) :
    ∑ u ∈ W.listAt R (j+1), f u =
      ∑ a ∈ W.useAt R, ∑ u ∈ W.listAt (W.start a) j, f (u ∪ {a}) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun t _ => t.2 ∪ {t.1})
    (fun _ h => W.list_cons (mem_sigma.mp h).1 (mem_sigma.mp h).2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv e
    have lt {a : ℕ} {u : Finset ℕ} (h : u ∈ W.listAt (W.start a) j) : ∀ d ∈ u, d < a :=
      fun _ hd => (W.mem_use ((W.list_iff.mp h).2.1 _ hd)).2.1.trans_le (W.start_le _)
    obtain ⟨he,hf⟩ := last_inj (lt (mem_sigma.mp hu).2) (lt (mem_sigma.mp hv).2) e
    exact congr (congrArg (fun x => Sigma.mk (β := fun _ : ℕ => Finset ℕ) x) he) hf
  · intro u hu
    obtain ⟨a,ha,v,hv,he⟩ := W.list_last hu
    exact ⟨⟨a,v⟩,mem_sigma.mpr ⟨ha,hv⟩,he⟩

theorem word_split (hq : W.tint q) (ha : a ∈ W.useAt R) (hu : u ∈ W.listAt (W.start a) j) :
    colour q ω W.A R (u ∪ {a}) =
      (W.pulse R a * ω a) * colour q ω W.A (W.start a) u := by
  have hc : {a} ∈ words (W.start a) R :=
    mem_words.mpr (singleton_subset_iff.mpr (mem_Ico.mpr ⟨W.start_le _,(W.mem_use ha).2.1⟩))
  rw [colour_joint q ω W.pos (W.use_sub ha).1 (mem_filter.mp hu).1 hc,
    colour_one,pulse,ite_eq_left ha,hq a (W.use_mono (W.mem_use ha).2.2.1 le_rfl ha)]
  push_cast
  ring

theorem chosen_sum (q : ℕ → ℂ) (R j : ℕ) (f : Bundle n B) :
    batch n B q ω W.A R (W.chosen R j) f =
    ∑ u ∈ W.listAt R j, colour q ω W.A R u • ship n B u (fun m => caps ξ T m u) f :=
  batch_filter f q ω W.A R (caps ξ T) (fun u => u.card = j ∧ W.sparse R u)

theorem batch_step (hq : W.tint q) (R j : ℕ) (f : Bundle n B) :
    batch n B q ω W.A R (W.chosen R (j+1)) f =
    ∑ a ∈ W.useAt R, (W.pulse R a * ω a) •
      ship n B {a} (fun m => caps ξ T m {a})
        (batch n B q ω W.A (W.start a) (W.chosen (W.start a) j) f) := by
  rw [chosen_sum,W.list_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [chosen_sum,map_sum,smul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hc : {a} ∈ words (W.start a) R :=
    mem_words.mpr (singleton_subset_iff.mpr (mem_Ico.mpr ⟨W.start_le _,(W.mem_use ha).2.1⟩))
  rw [W.word_split ω hq ha hu,map_smul,smul_smul,ship_ordered ξ T (mem_filter.mp hu).1 hc]

end Window


end

end Paper
end PierceResidues
