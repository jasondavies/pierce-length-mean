module

public import PierceIntervals

/-!
# Actual intervals and fresh grids

Give each atom of the open grid mass A/n. Its total mass is at most one.
This choice makes all residue sampling formulas exact and needs no
nonemptiness tests for fresh grids.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset
open scoped Classical

noncomputable section

variable {A Y C X D N n m : ℕ} {u v : Finset ℕ} {B : ℝ}

structure State where
  counts : Histogram
  removed : ℕ
  num : ℕ

def State.record (s : State) : Record := (s.counts, s.removed)

def State.prepend (s : State) (D n : ℕ) (u : Finset ℕ) : State :=
  ⟨hist D u + s.counts, gain n u * s.removed, s.num⟩

def state (D n X m : ℕ) : State :=
  ⟨hist D (digits n X m), gain n (digits n X m), output n X m⟩

theorem state_join (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (h : C ≤ X) (D : ℕ) :
    state D n X m =
      (state D (after n (digits n C m)) X (output n C m)).prepend D n (digits n C m) := by
  have hd := tail_disjoint hC hn hm h
  rw [state, tail_join hC hn hm h, hist_union hd, gain_join hn hd, output_tail hC hn hm h]
  rfl

theorem prepend_join (hn : 0 < n) (hd : Disjoint u v) (D : ℕ) (s : State) :
    s.prepend D n (u ∪ v) = (s.prepend D (after n u) v).prepend D n u := by
  simp only [State.prepend, hist_union hd, gain_join hn hd, add_assoc, mul_assoc]

def State.Valid (s : State) (n C : ℕ) : Prop :=
  0 < s.removed ∧ s.removed ∣ n ∧ 0 < s.num ∧ C * s.num < n / s.removed

theorem state_valid (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n)
    (hi : interior n C m) (D : ℕ) : (state D n C m).Valid n C :=
  ⟨gain_pos hn _, gain_dvd _ _, (output_open hC hm hn).mp hi⟩

theorem State.prepend_valid (s : State) (hn : 0 < n)
    (h : s.Valid (after n u) C) (D : ℕ) : (s.prepend D n u).Valid n C :=
  ⟨Nat.mul_pos (gain_pos hn _) h.1, (Nat.dvd_div_iff_mul_dvd (gain_dvd n u)).mp h.2.1,
    h.2.2.1, by rw [State.prepend, ← Nat.div_div_eq_div_mul]; exact h.2.2.2⟩

theorem State.den_prepend (s : State) (n D : ℕ) (u : Finset ℕ) :
    n / (s.prepend D n u).removed = after n u / s.removed :=
  (Nat.div_div_eq_div_mul _ _ _).symm

abbrev StateTest := State → ℂ

/-- One actual trajectory, restricted to an open endpoint. -/
def traceTest (ω : Weight N) (D n X m : ℕ) (F : StateTest) : ℂ :=
  if interior n X m then ω (product (digits n X m)) * F (state D n X m) else 0

/-- The actual grid, with each entering atom of mass A/n. -/
def runGrid (ω : Weight N) (D n A X : ℕ) (F : StateTest) : ℂ :=
  (A:ℂ) / n * ∑ m ∈ openStarts n A, traceTest ω D n X m F

/-- Taking a real word before continuing with an arbitrary law. -/
def prefixLaw (ω : Weight N) (D n A Y : ℕ) (K : ℕ → StateTest → ℂ) (F : StateTest) : ℂ :=
  realLaw A Y fun u =>
    ω (product u) * K (after n u) (fun s => F (s.prepend D n u))

def fresh (ω : Weight N) (D n A Y C : ℕ) (F : StateTest) : ℂ :=
  prefixLaw ω D n A Y (fun k => runGrid ω D k Y C) F

def hybrid (ω : Weight N) (D n Y X : ℕ) (F : StateTest) : ℂ :=
  fresh ω D n 1 Y X F

theorem prefix_join (ω : Weight N) (D : ℕ) (hn : 0 < n) (ha : 1 ≤ A)
    (hy : A ≤ Y) (hc : Y ≤ C) (K : ℕ → StateTest → ℂ) (F : StateTest) :
    prefixLaw ω D n A C K F =
      prefixLaw ω D n A Y (fun k => prefixLaw ω D k Y C K) F := by
  unfold prefixLaw
  rw [realLaw_split ha hy hc]
  unfold realLaw
  refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hd := adjacent_disjoint hu hv
  rw [product_union hd, ω.mul _ _ (product_pos (words_sub ha hu))
    (product_pos (words_sub (ha.trans hy) hv)), after_join hn hd]
  simp only [prepend_join hn hd]
  ring

theorem openStarts_card (hA : 0 < A) :
    (openStarts n A).card * A ≤ n := by
  have sub : openStarts n A ⊆ Icc 1 (n/A) := fun m h =>
    mem_Icc.mpr ⟨((mem_openStarts hA).mp h).1, (Nat.le_div_iff_mul_le hA).mpr
      (by rw [mul_comm]; exact ((mem_openStarts hA).mp h).2.le)⟩
  have b : (openStarts n A).card ≤ n / A := by simpa using card_le_card sub
  exact (Nat.mul_le_mul_right A b).trans (Nat.div_mul_le_self n A)

theorem openStarts_mass (hA : 0 < A) (hn : 0 < n) :
    (A:ℝ) / n * (openStarts n A).card ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, mul_comm]
  exact_mod_cast openStarts_card (n := n) hA

theorem runGrid_bound (ω : Weight N) (hn : 0 < n) (ha : 1 ≤ A) (hx : A ≤ X)
    (hB : 0 ≤ B) {F : StateTest} (hF : ∀ s, s.Valid n X → ‖F s‖ ≤ B) (D : ℕ) :
    ‖runGrid ω D n A X F‖ ≤ B := by
  rw [runGrid, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ B ?_)) (by positivity)) ?_
  · intro m hm
    have h := (mem_Icc.mp (mem_filter.mp hm).1).2
    rw [traceTest]
    split
    next hi =>
      rw [norm_mul, ω.unit _ (product_pos (digits_subset (ha.trans hx) h)), one_mul]
      exact hF _ (state_valid (ha.trans hx) hn h hi _)
    next => simpa using hB
  · rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left hB (openStarts_mass ha hn)

def continueTest (ω : Weight N) (D n C X : ℕ) (F : StateTest) (s : State) : ℂ :=
  if s.Valid n C then
    traceTest ω D (n/s.removed) X s.num (fun t =>
      F ⟨s.counts + t.counts, s.removed * t.removed, t.num⟩)
  else 0

theorem State.den_pos {s : State} (h : s.Valid n C) : 0 < n / s.removed :=
  Nat.div_pos (Nat.le_of_dvd (by
    have a := h.2.2.2
    exact Nat.pos_of_ne_zero fun hn => by simp [hn] at a) h.2.1) h.1

theorem continue_bound (ω : Weight N) (D n X : ℕ) (hc : 1 ≤ C) (hx : C ≤ X)
    (hB : 0 ≤ B) {F : StateTest} (hF : ∀ s, ‖F s‖ ≤ B) (s : State) :
    ‖continueTest ω D n C X F s‖ ≤ B := by
  unfold continueTest traceTest
  split
  next hv =>
    split
    next hi =>
      have hu := open_cut_mem hx hv.2.2.2.le
      rw [norm_mul, ω.unit _ (product_pos (words_sub hc hu)), one_mul]
      exact hF _
    next => simpa using hB
  next => simpa using hB


theorem tail_test (ω : Weight N) (D : ℕ) (hn : 0 < n) (hc : 1 ≤ C) (hx : C ≤ X)
    (hm : m ≤ n) (F : StateTest) :
    traceTest ω D n X m F =
    traceTest ω D n C m (continueTest ω D n C X F) := by
  by_cases h : interior n C m
  · have hv := state_valid hc hn hm h D
    have e : (state D n C m).num = output n C m := rfl
    have d : n / (state D n C m).removed = after n (digits n C m) := rfl
    rw [traceTest, traceTest, ite_eq_left h, continueTest, ite_eq_left hv, e, d, traceTest]
    simp only [← tail_interior hc hn hm hx]
    split
    next =>
      have hd := tail_disjoint hc hn hm hx
      have hv' := (output_open hc hm hn).mp h
      have ht := open_cut_mem hx hv'.2.le
      rw [state_join hc hn hm hx, tail_join hc hn hm hx, product_union hd,
        ω.mul _ _ (product_pos (digits_subset hc hm)) (product_pos (words_sub hc ht)), mul_assoc]
      rfl
    next => rw [mul_zero]
  · have h' : ¬interior n X m := fun hi => h (interior_prior hc hx (by simpa) hi)
    rw [traceTest, ite_eq_right h', traceTest, ite_eq_right h]

theorem run_continue (ω : Weight N) (D : ℕ) (hn : 0 < n) (ha : 1 ≤ A)
    (hc : A ≤ C) (hx : C ≤ X) (F : StateTest) :
    runGrid ω D n A X F = runGrid ω D n A C (continueTest ω D n C X F) := by
  unfold runGrid
  exact congrArg (_ * ·) (sum_congr rfl fun _ h =>
    tail_test ω D hn (ha.trans hc) hx (mem_Icc.mp (mem_filter.mp h).1).2 F)

theorem fresh_continue (ω : Weight N) (D : ℕ) (hn : 0 < n) (hy : 1 ≤ Y)
    (hc : Y ≤ C) (hx : C ≤ X) (F : StateTest) :
    fresh ω D n A Y X F = fresh ω D n A Y C (continueTest ω D n C X F) := by
  unfold fresh prefixLaw realLaw
  refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  dsimp only
  congr 1
  have hp := after_pos hn u
  rw [run_continue ω D hp hy hc hx]
  unfold runGrid
  refine congrArg (_ * ·) (sum_congr rfl fun m hm => ?_)
  rw [traceTest, traceTest]
  split
  next hi =>
    have hv := state_valid (hy.trans hc) hp (mem_Icc.mp (mem_filter.mp hm).1).2 hi D
    have hv' := State.prepend_valid _ hn hv D
    rw [continueTest, ite_eq_left hv, continueTest, ite_eq_left hv', State.den_prepend]
    simp only [State.prepend, traceTest, add_assoc, mul_assoc]
  next => rfl

theorem prefix_start (ω : Weight N) (D : ℕ) (n A : ℕ) (ha : 0 < A)
    (K : ℕ → StateTest → ℂ) (F : StateTest) :
    prefixLaw ω D n A A K F = K n F := by
  have one : ω 1 = 1 := by
    have e := ω.mul 1 1 (by decide) (by decide)
    rw [one_mul] at e
    have ne : ω 1 ≠ 0 := fun h => by
      have := ω.unit 1 (by decide)
      simp [h] at this
    exact mul_left_cancel₀ ne (e.symm.trans (mul_one _).symm)
  have h0 : hist D ∅ = 0 := by ext; simp [hist]
  have pre : ∀ s : State, s.prepend D n ∅ = s := by
    intro s
    simp [State.prepend, h0, gain, product]
  simp [prefixLaw, realLaw, words, mass, one, after, denominator, product, pre,
    div_self (by exact_mod_cast ha.ne' : (A:ℂ) ≠ 0)]

theorem hybrid_start (ω : Weight N) (D n X : ℕ) (F : StateTest) :
    hybrid ω D n 1 X F = runGrid ω D n 1 X F :=
  prefix_start ω D n 1 (by decide) (fun k => runGrid ω D k 1 X) F

def pairBound (N D n A Y C : ℕ) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (F : StateTest) (B : ℝ), 0 ≤ B → (∀ s, ‖F s‖ ≤ B) →
    ‖runGrid ω D n A C F - fresh ω D n A Y C F‖ ≤ B * E

theorem hybrid_local_bound {E : ℝ} (ha : 1 ≤ A)
    (f g : WordTest) (hB : 0 ≤ B) (hf : ∀ u ∈ words 1 A, ‖f u‖ ≤ B)
    (hg : ∀ u ∈ words 1 A, ‖g u‖ ≤ B)
    (P : ℕ → Prop) [DecidablePred P] (he : 0 ≤ E)
    (h : ∀ u ∈ words 1 A, P (after n u) → ‖f u - g u‖ ≤ B * E) {δ : ℝ}
    (loss : ∑ u ∈ words 1 A with ¬ P (after n u), mass 1 A u ≤ δ) :
    ‖realLaw 1 A f - realLaw 1 A g‖ ≤ B * (E + 2 * δ) := by
  have key : ∑ u ∈ words 1 A, mass 1 A u *
      (B * E + if P (after n u) then 0 else 2 * B) ≤ B * (E + 2 * δ) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, mass_sum le_rfl ha, one_mul, mul_ite, mul_zero]
    rw [sum_ite, sum_const_zero, zero_add, ← sum_mul]
    nlinarith
  rw [realLaw, realLaw, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) key)
  intro u hu
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg _ _ _)
  split
  next hp => simpa using h u hu hp
  next => exact (norm_sub_le _ _).trans (by nlinarith [hf _ hu, hg _ hu])

theorem hybrid_step (ω : Weight N) (D : ℕ) (hn : 0 < n) (ha : 1 ≤ A) (hy : A ≤ Y)
    (hc : Y ≤ C) (hx : C ≤ X) (hB : 0 ≤ B) {F : StateTest} (hF : ∀ s, ‖F s‖ ≤ B)
    {P : ℕ → Prop} [DecidablePred P] {E δ : ℝ} (he : 0 ≤ E)
    (pair : ∀ m, m ∣ n → P m → pairBound N D m A Y C E)
    (loss : ∑ u ∈ words 1 A with ¬ P (after n u), mass 1 A u ≤ δ) :
    ‖hybrid ω D n A X F - hybrid ω D n Y X F‖ ≤ B * (E + 2 * δ) := by
  let f (u : Finset ℕ) (s : State) := F (s.prepend D n u)
  let g (u : Finset ℕ) := runGrid ω D (after n u) A X (f u)
  let r (u : Finset ℕ) := fresh ω D (after n u) A Y X (f u)
  have hr (u : Finset ℕ) : ‖r u‖ ≤ B := by
    unfold r fresh prefixLaw realLaw
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (model_const ha hy B).le)
    intro v hv
    have := ω.unit _ (product_pos (words_sub ha hv))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ _),
      this, one_mul]
    exact mul_le_mul_of_nonneg_left
      (runGrid_bound ω (after_pos (after_pos hn u) _) (ha.trans hy) (hc.trans hx) hB (fun _ _ => hF _) D)
      (mass_nonneg _ _ _)
  have eq : hybrid ω D n Y X F =
      realLaw 1 A (fun u => ω (product u) * r u) :=
    prefix_join ω D hn le_rfl ha hy (fun m => runGrid ω D m Y X) F
  rw [eq]
  change ‖realLaw 1 A (fun u => ω (product u) * g u) - _‖ ≤ _
  refine hybrid_local_bound ha _ _ hB ?_ ?_ P he ?_ loss
  · intro u hu
    rw [norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    exact runGrid_bound ω (after_pos hn u) ha (hy.trans (hc.trans hx)) hB
      (fun _ _ => hF _) D
  · intro u hu
    rw [norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    exact hr u
  · intro u hu ok
    rw [← mul_sub, norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    have hm := after_pos hn u
    unfold g r
    rw [run_continue ω D hm ha (hy.trans hc) hx,
      fresh_continue ω D hm (ha.trans hy) hc hx]
    exact pair _ (after_dvd _ _) ok ω _ _ hB
      (continue_bound _ _ _ _ (ha.trans (hy.trans hc)) hx hB (fun _ => hF _))

end

end Paper
end PierceResidues
