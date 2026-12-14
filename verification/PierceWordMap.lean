module

public import PierceIsometry

/-!
# Products of the actual digit maps and the centered comparison

The uniform input has just conductor one. For a fixed pair of words the
difference of the two residue vectors is the image of the centered first
word under the digit maps of the second.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {A Y C B n m a Q : ℕ} {u v : Finset ℕ} {f : Space B}

def sequenceMap (B : ℕ) : ℕ → List ℕ → Space B →ₗ[ℂ] Space B
  | _, [] => LinearMap.id
  | n, a :: l => (sequenceMap B (denominator n a) l).comp (push B n a)

def wordMap (B n : ℕ) (u : Finset ℕ) := sequenceMap B n (listed u)

theorem step_coprime {c : Cell} (hn : 0 < c.den) (h : c.den.Coprime c.modulus) (a : ℕ) :
    (c.step a).den.Coprime (c.step a).modulus := run_admissible c hn h [a]

theorem sequenceMap_wave (c : Cell) (hn : 0 < c.den) (hc : c.den.Coprime c.modulus)
    (B : ℕ) (l : List ℕ) : sequenceMap B c.den l (wave B c) = wave B (c.run l) := by
  induction l generalizing c with
  | nil => rfl
  | cons a u ih =>
    rw [sequenceMap, LinearMap.comp_apply, push_wave _ hn hc]
    exact ih (c.step a) (den_pos hn a) (step_coprime hn hc a)

theorem sequenceMap_append (B : ℕ) (hn : 0 < n) (l k : List ℕ) (f : Space B) :
    sequenceMap B n (l ++ k) f =
      sequenceMap B (denominator n l.prod) k (sequenceMap B n l f) := by
  induction l generalizing n f with
  | nil => simp [denominator, sequenceMap]
  | cons a u ih =>
    rw [List.cons_append, sequenceMap, LinearMap.comp_apply,
      ih (den_pos hn a), List.prod_cons, den_mul hn]
    rfl

theorem listed_union (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    listed (u ∪ v) = listed u ++ listed v := by
  have p : (listed u ++ listed v).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(sortedLT_sort _).pairwise, (sortedLT_sort _).pairwise, ?_⟩
    intro a ha b hb
    have l := (mem_Ico.mp (mem_words.mp hu ((mem_sort _).mp ha))).2
    have r := (mem_Ico.mp (mem_words.mp hv ((mem_sort _).mp hb))).1
    exact l.trans_le r
  have h := (List.toFinset_sort (· ≤ ·) p.nodup).mpr (p.pairwise.imp (fun h => h.le))
  rw [List.toFinset_append, listed_set, listed_set] at h
  exact h

theorem wordMap_union (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C)
    (f : Space B) :
    wordMap B n (u ∪ v) f = wordMap B (after n u) v (wordMap B n u f) := by
  unfold wordMap
  rw [listed_union hu hv, sequenceMap_append _ hn, listed_product]
  rfl

theorem Supports.sequence (h : Supports n Q f) (hn : 0 < n) {l : List ℕ} (hp : 0 < l.prod) :
    Supports (denominator n l.prod) (Q*l.prod) (sequenceMap B n l f) := by
  induction l generalizing n Q f with
  | nil => simpa [denominator, sequenceMap] using h
  | cons a u ih =>
    rw [List.prod_cons] at hp
    have a' := Nat.pos_of_mul_pos_right hp
    have u' := Nat.pos_of_mul_pos_left hp
    rw [sequenceMap, LinearMap.comp_apply, List.prod_cons, den_mul hn, ← mul_assoc]
    exact ih (h.push a') (den_pos hn a) u'

theorem Supports.word (h : Supports n Q f) (hn : 0 < n) (hp : 0 < product u) :
    Supports (after n u) (Q*product u) (wordMap B n u f) := by
  have e := h.sequence hn (l := listed u) (by rw [listed_product]; exact hp)
  rw [listed_product] at e
  exact e

theorem sequence_norm_sq (h : Supports n Q f) (hn : 0 < n) {l : List ℕ}
    (hp : 0 < l.prod) (hb : Q*l.prod ≤ B) :
    ‖sequenceMap B n l f‖^2 * (n.gcd l.prod : ℝ) = ‖f‖^2 * (l.prod : ℝ) := by
  induction l generalizing n Q f with
  | nil => simp [sequenceMap]
  | cons a u ih =>
    rw [List.prod_cons] at hp hb
    have a' := Nat.pos_of_mul_pos_right hp
    have u' := Nat.pos_of_mul_pos_left hp
    rw [← mul_assoc] at hb
    have t := ih (h.push a') (den_pos hn a) u' hb
    have b := push_norm_sq hn a' ((Nat.le_mul_of_pos_right _ u').trans hb) h
    rw [sequenceMap, LinearMap.comp_apply, List.prod_cons, split_gcd hn, Nat.cast_mul,
      Nat.cast_mul, mul_comm (n.gcd a : ℝ), ← mul_assoc]
    unfold denominator at t ⊢
    rw [t, mul_right_comm, b, mul_assoc]

theorem word_norm_sq (h : Supports n Q f) (hn : 0 < n) (hp : 0 < product u)
    (hb : Q * product u ≤ B) :
    ‖wordMap B n u f‖^2 * (gain n u : ℝ) = ‖f‖^2 * (product u : ℝ) := by
  have e := sequence_norm_sq h hn (l := listed u) (by rwa [listed_product]) (by rwa [listed_product])
  rw [listed_product] at e
  exact e


def baseCell (n : ℕ) : Cell := ⟨n,1,0⟩

def uniform (B : ℕ) := wave B (baseCell 1)

theorem wave_base (n B : ℕ) : wave B (baseCell n) = uniform B := rfl

theorem uniform_support (n B : ℕ) : Supports n 1 (uniform B) :=
  wave_support (baseCell n) B (by exact Nat.zero_lt_one) (Nat.coprime_one_right n)

theorem uniform_norm {B : ℕ} (h : 1 ≤ B) : ‖uniform B‖ = 1 := by
  have e := wave_inner (baseCell 1) (baseCell 1) Nat.zero_lt_one h
  have t : ‖uniform B‖^2 = 1 := by
    simpa [uniform, overlap, baseCell, pow_two] using congrArg Complex.re e
  nlinarith [norm_nonneg (uniform B)]

theorem coordinate_uniform (hd : 0 < m) (hb : m ≤ B) (x : (ZMod m)ˣ) :
    row (uniform B) m x = if m = 1 then 1 else 0 := by
  have := NeZero.mk hd.ne'
  rw [uniform, row_wave _ hd hb]
  simp [coordinate, baseCell, phase_eq]

theorem run_phase (c : Cell) (l : List ℕ) :
    (c.run l).phase = affine 1 c.phase l := by
  induction l generalizing c with
  | nil => rfl
  | cons a u ih =>
    rw [affine_cons]
    exact ih (c.step a)

theorem base_run (hn : 0 < n) (u : Finset ℕ) : (baseCell n).run (listed u) = residue n u := by
  have e := run_formula (baseCell n) hn (listed u)
  rw [listed_product] at e
  have t := run_phase (baseCell n) (listed u)
  have h : ∀ c d : Cell, c.den = d.den → c.modulus = d.modulus → c.phase = d.phase → c = d := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl
    rfl
  exact h _ _ e.1 (e.2.trans (one_mul _)) t

theorem word_uniform (hn : 0 < n) (B : ℕ) (u : Finset ℕ) :
    wordMap B n u (uniform B) = wave B (residue n u) := by
  rw [wordMap, ← wave_base n B, ← base_run hn]
  exact sequenceMap_wave (baseCell n) hn (Nat.coprime_one_right n) B (listed u)

def center (B : ℕ) : Space B →ₗ[ℂ] Space B where
  toFun v := v - row v 1 1 • uniform B
  map_add' v w := by rw [row_add, add_smul]; abel
  map_smul' z v := by rw [RingHom.id_apply, row_smul, smul_sub, smul_smul]

theorem wave_mass (c : Cell) (hb : 1 ≤ B) : row (wave B c) 1 1 = 1 := by
  rw [row_wave _ Nat.zero_lt_one hb]
  have h : -(c.phase : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [coordinate, phase_eq, h]

theorem center_wave (c : Cell) (hb : 1 ≤ B) :
    center B (wave B c) = wave B c - uniform B := by
  change wave B c - row (wave B c) 1 1 • uniform B = _
  rw [wave_mass c hb, one_smul]

theorem pair_center (hn : 0 < n) (hb : 1 ≤ B) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    wave B (residue n (u ∪ v)) - wave B (second n Y (u ∪ v)) =
    wordMap B (after n u) v (center B (wordMap B n u (uniform B))) := by
  obtain ⟨l,r⟩ := split_filters hu hv
  rw [second, l, r, ← word_uniform hn, wordMap_union hn hu hv,
    ← word_uniform (after_pos hn u), word_uniform hn, center_wave _ hb, map_sub]

end

end Paper
end PierceResidues
