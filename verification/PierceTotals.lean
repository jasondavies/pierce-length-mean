module

public import PierceDifference
public import PierceCombine
public import PierceInventory

/-!
# The two interval lengths are determined by a single cell histogram
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i k l : ℕ}

def preCount (Y : ℕ) (u : Finset ℕ) := (u.filter (· < Y)).card
def postCount (Y : ℕ) (u : Finset ℕ) := (u.filter (fun a => ¬a < Y)).card

theorem both_counts (Y : ℕ) (u : Finset ℕ) : preCount Y u + postCount Y u = u.card :=
  card_filter_add_card_filter_not ..

theorem post_interval (hu : u ∈ words A C) (Y : ℕ) :
    postCount Y u = (u ∩ Ico Y C).card := by
  unfold postCount
  congr 1
  ext a
  simp only [mem_filter,mem_inter,mem_Ico,not_lt]
  exact ⟨fun h => ⟨h.1,h.2,(mem_Ico.mp (mem_words.mp hu h.1)).2⟩,
    fun h => ⟨h.1,h.2.1⟩⟩

theorem pre_from_hist (hd : 2 ≤ D) (ha : 0 < A) (hu : u ∈ words A C) (i : ℕ) :
    preCount (D^i) u = ∑ k ∈ range i, hist D u k := by
  have e : ∀ a ∈ u, (Nat.log D a < i ↔ a < D^i) := fun a h =>
    (Nat.log_lt_iff_lt_pow hd (Nat.ne_of_gt (ha.trans_le (mem_Ico.mp (mem_words.mp hu h)).1)))
  unfold preCount
  rw [card_eq_sum_card_fiberwise (f := Nat.log D) (t := range i)
    (fun a h => mem_range.mpr ((e a (mem_filter.mp h).1).mpr (mem_filter.mp h).2))]
  refine sum_congr rfl fun k hk => congrArg Finset.card ?_
  rw [filter_filter]
  exact filter_congr fun a h => and_iff_right_of_imp fun he =>
    (e a h).mp (he.symm ▸ mem_range.mp hk)

theorem hist_lengths (hd : 2 ≤ D) (ha : 0 < A) (hu : u ∈ words A C)
    (hv : v ∈ words A C) (h : hist D u = hist D v) (i : ℕ) :
    preCount (D^i) u = preCount (D^i) v ∧ postCount (D^i) u = postCount (D^i) v := by
  have he : preCount (D^i) u = preCount (D^i) v := by
    rw [pre_from_hist hd ha hu,pre_from_hist hd ha hv,h]
  have eq : u.card = v.card := by
    rw [← hist_total (mem_words.mpr (words_sub ha hu)) D,
      ← hist_total (mem_words.mpr (words_sub ha hv)) D,h]
  exact ⟨he, by have := both_counts (D^i) u; have := both_counts (D^i) v; omega⟩

theorem counts_joint (P S : Gate) (n Y i j : ℕ) (u : Finset ℕ) :
    combineTests Y (atCount P i) (atCount S j) n u ↔
    preCount Y u = i ∧ postCount Y u = j ∧ combineTests Y P S n u := by
  unfold combineTests atCount preCount postCount
  tauto

theorem length_filter (hd : 2 ≤ D) (ha : 0 < A)
    (P S : Gate) (n i : ℕ) (hu : u ∈ words A C) (h : allowed A (D^i) C u) :
    (applyCounts A (D^i) C (acceptedSet A C n (combineTests (D^i) P S))).filter
        (fun v => hist D v = hist D u) =
    (acceptedSet A C n (combineTests (D^i) (atCount P (preCount (D^i) u))
      (atCount S (postCount (D^i) u)))).filter (fun v => hist D v = hist D u) := by
  ext v
  simp only [mem_filter,applyCounts,acceptedSet,counts_joint]
  by_cases hv : v ∈ words A C
  · by_cases he : hist D v = hist D u
    · obtain ⟨hl,hr⟩ := hist_lengths hd ha hv hu he i
      have hs : v.card = u.card := by rw [← both_counts (D^i) v,hl,hr,both_counts]
      have hx : allowed A (D^i) C v := by
        unfold allowed at h ⊢
        rwa [hs,← post_interval hv,hr,post_interval hu]
      simp [hl,hr,he,hx]
    simp [he]
  simp [hv]


end

end Paper
end PierceResidues
