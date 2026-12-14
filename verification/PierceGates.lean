module

public import PierceBundle

/-!
# A denominator test along the successive digits of a word
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

abbrev Gate := ℕ → Finset ℕ → Prop

def caps (ξ T : ℝ) (m : ℕ) (u : Finset ℕ) :=
  ∀ a ∈ u, log (Nat.gcd (after m (u.filter (· < a))) a) ≤ rho ξ*T

def combineTests (Y : ℕ) (P S : Gate) (m : ℕ) (u : Finset ℕ) :=
  P m (u.filter (· < Y)) ∧ S (after m (u.filter (· < Y))) (u.filter (fun a => ¬a < Y))

theorem caps_empty (ξ T : ℝ) (m : ℕ) : caps ξ T m ∅ := by simp [caps]

theorem after_empty (m : ℕ) : after m ∅ = m := by simp [after,denominator,product]

theorem caps_single (ξ T : ℝ) (m a : ℕ) :
    caps ξ T m {a} ↔ log (m.gcd a) ≤ rho ξ*T := by
  simp [caps,show ({a}:Finset ℕ).filter (· < a) = ∅ by ext; simp; grind,after_empty]

theorem separate_tests (hu : u ∈ words A Y) (hv : v ∈ words Y C)
    (P S : Gate) (m : ℕ) :
    combineTests Y P S m (u ∪ v) ↔ P m u ∧ S (after m u) v := by
  obtain ⟨hl,hr⟩ := split_filters hu hv
  rw [combineTests,hl,hr]

theorem before_left (hv : v ∈ words Y C) (ha : a < Y) :
    (u ∪ v).filter (· < a) = u.filter (· < a) := by
  rw [filter_union,(filter_eq_empty_iff (s := v) (p := (· < a))).mpr (by
    intro b hb
    exact (ha.le.trans (mem_Ico.mp (mem_words.mp hv hb)).1).not_gt),union_empty]

theorem before_right (hu : u ∈ words A Y) (ha : Y ≤ a) :
    (u ∪ v).filter (· < a) = u ∪ v.filter (· < a) := by
  rw [filter_union,(filter_eq_self (s := u) (p := (· < a))).mpr (fun _ hb =>
    (mem_Ico.mp (mem_words.mp hu hb)).2.trans_le ha)]

theorem caps_union (ξ T : ℝ) (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    caps ξ T n (u ∪ v) ↔ caps ξ T n u ∧ caps ξ T (after n u) v := by
  unfold caps
  rw [forall_mem_union]
  refine and_congr (forall_congr' fun a => forall_congr' fun ha => ?_)
    (forall_congr' fun a => forall_congr' fun ha => ?_)
  · rw [before_left hv (mem_Ico.mp (mem_words.mp hu ha)).2]
  · rw [before_right hu (mem_Ico.mp (mem_words.mp hv ha)).1,
      after_join hn ((adjacent_disjoint hu hv).mono_right (filter_subset ..))]

theorem ship_congr (u : Finset ℕ) {P S : ℕ → Prop}
    (h : ∀ m, 0 < m → m ∣ n → (P m ↔ S m)) (f : Bundle n B) :
    ship n B u P f = ship n B u S f := by
  rw [← pin_decomp f,map_sum,map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [ship_pin,ship_pin]
  simp only [h _ (residual_pos r) (residual_dvd r)]

theorem ship_empty (ξ T : ℝ) (f : Bundle n B) :
    ship n B ∅ (fun m => caps ξ T m ∅) f = f := by
  rw [← pin_decomp f,map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [ship_pin,ite_eq_left (caps_empty ξ T _),landed_empty]
  simp [wordMap,listed,sequenceMap]

theorem ship_ordered (ξ T : ℝ) (hu : u ∈ words A Y) (hv : v ∈ words Y C) (f : Bundle n B) :
    ship n B v (fun m => caps ξ T m v) (ship n B u (fun m => caps ξ T m u) f) =
    ship n B (u ∪ v) (fun m => caps ξ T m (u ∪ v)) f := by
  rw [ship_join hu hv]
  exact ship_congr _ (fun _ h _ => (caps_union ξ T h hu hv).symm) _


end

end Paper
end PierceResidues
