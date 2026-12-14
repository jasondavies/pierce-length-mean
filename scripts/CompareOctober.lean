module

public import PierceLengthMean.Chain
public import PierceResults

/-!
# Comparing the October and current definitions

The October project defines a prefix by indexing the remainder sequence.
The current project stops the recursion at a digit cutoff or at zero.
We compare the two lists up to the actual stopping time, then transfer
the main length bounds to the original functions. This check is separate
from both projects. See PUBLICATION.md for the command.
-/

public section

namespace CompareOctober

open Real Filter
open PierceResidues.Paper
open PierceLengthMean (pre digit rem rem_succ_eq)
open PierceResidues (Trace)

theorem length_agrees (N m : ℕ) : PierceLengthMean.len N m = len N m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [PierceLengthMean.len, len]
    | succ m =>
      rw [PierceLengthMean.len, len, ih _ (Nat.mod_lt N (Nat.succ_pos _))]

theorem average_agrees (N : ℕ) : PierceLengthMean.meanLen N = Q N := by
  simp only [PierceLengthMean.meanLen, Q, full, length_agrees]

theorem reduced_agrees (N : ℕ) : PierceLengthMean.meanLenCoprime N = Qcoprime N := by
  simp only [PierceLengthMean.meanLenCoprime, PierceLengthMean.coprimeNums, Qcoprime, meanOn,
    reduced, full, length_agrees]

/-- Read one more digit by removing the initial remainder. -/
theorem prefix_succ (N m k : ℕ) : pre N m (k+1) = N/m :: pre N (N%m) k := by
  have hd : digit N m ∘ Nat.succ = digit N (N%m) := by
    funext i
    change N / rem N m (i+1) = _
    rw [rem_succ_eq]
    rfl
  rw [pre, List.range_succ_eq_map, List.map_cons, List.map_map, hd]
  rfl

theorem trace_agrees {N m : ℕ} {u : List ℕ} (h : Trace N m u 0) :
    pre N m u.length = u := by
  induction u generalizing m with
  | nil => rfl
  | cons a u ih =>
    rw [Trace] at h
    rw [List.length_cons, prefix_succ, h.2.1, ih h.2.2]

/-- The old list of all digits includes exactly the final division. -/
theorem word_agrees {N m : ℕ} (hm : m ≤ N) :
    pre N m (PierceLengthMean.len N m) = fullWord N m := by
  have hu := full_trace hm
  rw [length_agrees, ← hu.2.2]
  exact trace_agrees hu.2.1

theorem last_agrees {N m : ℕ} (hm : m ∈ full N) :
    digit N m (PierceLengthMean.len N m - 1) = lastDigit N m := by
  rw [← PierceLengthMean.pre_getLastD (PierceLengthMean.len_pos (Finset.mem_Icc.mp hm).1),
    word_agrees (Finset.mem_Icc.mp hm).2, lastDigit, dite_eq_left hm]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (full_nonempty hm)]
  rfl

theorem record_agrees {N m : ℕ} (hm : m ≤ N) (D X : ℕ) :
    digitRecord N D ((pre N m (PierceLengthMean.len N m)).toFinset.filter (· < X)) =
      observed N D X m := by
  rw [word_agrees hm, observed]

theorem lower_tail :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ,
      s = Finset.Icc 1 N ∨ s = PierceLengthMean.coprimeNums N →
      ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ log N / (100 * log (log N)) →
        (↑(s.filter fun m => PierceLengthMean.len N m ≤ j).card:ℝ) / s.card ≤
          K * exp (-c * log N / j) := by
  obtain ⟨c,K,hc,hK,h⟩ := mean_and_tail
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [h] with N hN s hs j hj hL
  simpa only [length_agrees] using (hN s hs).2 j hj hL

theorem lower_bound :
    ∀ᶠ N : ℕ in atTop,
      log N / (100 * log (log N)) ≤ PierceLengthMean.meanLen N ∧
      log N / (100 * log (log N)) ≤ PierceLengthMean.meanLenCoprime N := by
  filter_upwards [uniform_mean, coprime_mean] with N h1 h2
  rw [average_agrees, reduced_agrees]
  exact ⟨h1, h2⟩

#print axioms record_agrees
#print axioms last_agrees
#print axioms lower_tail
#print axioms lower_bound
end CompareOctober
