module

public import PierceRun

/-!
# Restoring the endpoints of the actual grid

Until the last step we use only trajectories with an interior output.
Their complement includes all terminations. Its exact mass is read from
the same comparison using constant test and trivial phase.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset
open scoped Classical

noncomputable section

variable {A Y C X D N n m : ℕ} {u v : Finset ℕ} {B E : ℝ}

def discarded (n X : ℕ) : Finset ℕ := (full n).filter (fun m => ¬ interior n X m)

def missingMass (n X : ℕ) : ℝ := ((discarded n X).card : ℝ) / n

theorem inside_run (ω : Weight N) (n D : ℕ) (hx : 1 ≤ X) (F : StateTest) :
    runGrid ω D n 1 X F =
      (∑ m ∈ full n with interior n X m, ω (product (digits n X m)) * F (state D n X m)) /
      (n:ℂ) := by
  have e : {m ∈ openStarts n 1 | interior n X m} = {m ∈ full n | interior n X m} := by
    ext m
    simp only [mem_filter, openStarts]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (interior_start hx
      (by simpa using (mem_Icc.mp h.1).2 : 1*m ≤ n) h.2).2⟩, h.2⟩⟩
  rw [runGrid, ← e, sum_filter]
  unfold traceTest
  rw [Nat.cast_one, one_div, mul_comm, ← div_eq_mul_inv]

theorem discarded_nonneg (n X : ℕ) : 0 ≤ missingMass n X := by
  unfold missingMass
  positivity

theorem term_discarded (n X : ℕ) :
    terminated n X (full n) ≤ missingMass n X := by
  rw [terminated, avg, full_card, sum_boole, missingMass]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro m hm
  obtain ⟨h, he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨h, fun hi => hi.1.ne' he⟩

theorem run_one (hn : 0 < n) (hx : 1 ≤ X) (N D : ℕ) :
    runGrid (trivialWeight N) D n 1 X (fun _ => 1) =
      (1:ℂ) - (missingMass n X : ℂ) := by
  rw [inside_run _ _ _ hx]
  have a : ({m ∈ full n | interior n X m}.card : ℂ) + ((discarded n X).card : ℂ) = n := by
    rw [← Nat.cast_add, discarded, card_filter_add_card_filter_not, full_card]
  simp only [trivialWeight, sum_const, nsmul_eq_mul, mul_one, missingMass,
    Complex.ofReal_div, Complex.ofReal_natCast]
  have ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_eq_iff ne, sub_mul, div_mul_cancel₀ _ ne, one_mul]
  exact eq_sub_of_add_eq a

theorem discrepancy_decompose (ω : Weight N) (n D : ℕ) (hx : 1 ≤ X) (f : Record → ℂ) :
    discrepancy n X (weighted ω n D f) =
      ((∑ m ∈ discarded n X, weighted ω n D f (digits n X m)) / (n:ℂ)) +
      (runGrid ω D n 1 X (fun s => f s.record) - realLaw 1 X (weighted ω n D f)) := by
  change (∑ m ∈ full n, weighted ω n D f (digits n X m)) / (n:ℂ) -
    realLaw 1 X (weighted ω n D f) = _
  rw [← sum_filter_add_sum_filter_not _ (interior n X), add_div, inside_run _ _ _ hx, discarded]
  simp only [weighted, state, State.record, record, gain]
  ring

theorem dropped_bound (ω : Weight N) (n D : ℕ) (hx : 1 ≤ X) {f : Record → ℂ}
    (hf : ∀ r, ‖f r‖ ≤ B) :
    ‖(∑ m ∈ discarded n X, weighted ω n D f (digits n X m)) / (n:ℂ)‖ ≤ B * missingMass n X := by
  rw [norm_div, Complex.norm_natCast, missingMass, ← mul_div_assoc, mul_comm B]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun m hm => ?_
  have h := (mem_Icc.mp (mem_filter.mp hm).1).2
  rw [weighted, norm_mul, ω.unit _ (product_pos (digits_subset hx h)), one_mul]
  exact hf _

def interiorLaw (N n D X : ℕ) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (f : Record → ℂ) (B : ℝ), 0 ≤ B → (∀ r, ‖f r‖ ≤ B) →
    ‖runGrid ω D n 1 X (fun s => f s.record) - realLaw 1 X (weighted ω n D f)‖ ≤ B * E

theorem interiorLaw.loss (h : interiorLaw N n D X E) (hn : 0 < n) (hx : 1 ≤ X) :
    missingMass n X ≤ E := by
  have e : realLaw 1 X (weighted (trivialWeight N) n D (fun _ => 1)) = 1 := by
    simp only [realLaw, weighted, trivialWeight, mul_one, ← Complex.ofReal_sum, mass_sum le_rfl hx,
      Complex.ofReal_one]
  have b := h (trivialWeight N) (fun _ => 1) 1 zero_le_one (fun _ => norm_one.le)
  rw [run_one hn hx, e, sub_right_comm, sub_self, zero_sub, norm_neg, one_mul,
    Complex.norm_of_nonneg (discarded_nonneg _ _)] at b
  exact b

theorem interiorLaw.restore (h : interiorLaw N n D X E) (hn : 0 < n) (hx : 1 ≤ X) :
    weightedAt N n n D X (2 * E) := by
  intro ω f B hB hf
  rw [discrepancy_decompose ω n D hx]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((dropped_bound ω n D hx hf).trans
    (mul_le_mul_of_nonneg_left (h.loss hn hx) hB)) (h ω f B hB hf)).trans ?_
  exact le_of_eq (by ring)

theorem interiorLaw.terminate (h : interiorLaw N n D X E) (hn : 0 < n) (hx : 1 ≤ X) :
    terminated n X (full n) ≤ E := (term_discarded _ _).trans (h.loss hn hx)

theorem realLaw_bound_single (ha : 1 ≤ A) (hx : A ≤ X) {f : WordTest}
    (hf : ∀ u ∈ words A X, ‖f u‖ ≤ B) : ‖realLaw A X f‖ ≤ B := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (model_const ha hx B).le)
  intro u hu
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf u hu) (mass_nonneg _ _ _)

/-- Only the record, with the numerator dropped. -/
def lastBound (N D n A X : ℕ) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (f : Record → ℂ) (B : ℝ), 0 ≤ B → (∀ r, ‖f r‖ ≤ B) →
    ‖runGrid ω D n A X (fun s => f s.record) - realLaw A X (weighted ω n D f)‖ ≤ B * E


def preRecord (D n : ℕ) (u : Finset ℕ) (r : Record) : Record := (hist D u + r.1, gain n u * r.2)

theorem realLaw_prepend (ω : Weight N) (D : ℕ) (hn : 0 < n) (ha : 1 ≤ A) (hx : A ≤ X)
    (f : Record → ℂ) :
    realLaw 1 X (weighted ω n D f) =
      realLaw 1 A fun u => ω (product u) *
        realLaw A X (weighted ω (after n u) D (fun r => f (preRecord D n u r))) := by
  rw [realLaw_split le_rfl ha hx]
  unfold realLaw
  refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hd := adjacent_disjoint hu hv
  have e : record n D (u ∪ v) = preRecord D n u (record (after n u) D v) :=
    Prod.ext (hist_union hd D) (gain_join hn hd)
  rw [weighted, weighted, product_union hd, e,
    ω.mul _ _ (product_pos (mem_words.mp hu)) (product_pos (words_sub ha hv))]
  ring

theorem hybrid_end (ω : Weight N) (D : ℕ) (hn : 0 < n) (ha : 1 ≤ A) (hx : A ≤ X)
    (hB : 0 ≤ B) {f : Record → ℂ} (hf : ∀ s, ‖f s‖ ≤ B)
    {P : ℕ → Prop} [DecidablePred P] {δ : ℝ} (he : 0 ≤ E)
    (last : ∀ m, m ∣ n → P m → lastBound N D m A X E)
    (loss : ∑ u ∈ words 1 A with ¬ P (after n u), mass 1 A u ≤ δ) :
    ‖hybrid ω D n A X (fun s => f s.record) - realLaw 1 X (weighted ω n D f)‖ ≤
      B * (E + 2 * δ) := by
  rw [realLaw_prepend ω D hn ha hx f]
  unfold hybrid fresh prefixLaw
  refine hybrid_local_bound ha _ _ hB ?_ ?_ P he ?_ loss
  · intro u hu
    rw [norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    exact runGrid_bound ω (after_pos hn u) ha hx hB (fun _ _ => hf _) D
  · intro u hu
    rw [norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    refine realLaw_bound_single ha hx fun v hv => ?_
    rw [weighted, norm_mul, ω.unit _ (product_pos (words_sub ha hv)), one_mul]
    exact hf _
  · intro u hu ok
    rw [← mul_sub, norm_mul, ω.unit _ (product_pos (mem_words.mp hu)), one_mul]
    exact last _ (after_dvd n u) ok ω (fun r => f (preRecord D n u r)) B hB (fun _ => hf _)

def segment (N D n A X : ℕ) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (f : Record → ℂ) (B : ℝ), 0 ≤ B → (∀ s, ‖f s‖ ≤ B) →
    ‖hybrid ω D n A X (fun s => f s.record) - realLaw 1 X (weighted ω n D f)‖ ≤ B * E

theorem segment_step (hn : 0 < n) (ha : 1 ≤ A) (hy : A ≤ Y)
    (hc : Y ≤ C) (hx : C ≤ X) {P : ℕ → Prop} [DecidablePred P] {δ R : ℝ} (he : 0 ≤ E)
    (pair : ∀ m, m ∣ n → P m → pairBound N D m A Y C E)
    (loss : ∑ u ∈ words 1 A with ¬ P (after n u), mass 1 A u ≤ δ)
    (next : segment N D n Y X R) :
    segment N D n A X (E + 2 * δ + R) := by
  intro ω f B hb hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (hybrid ω D n Y X (fun s => f s.record)) _).trans ?_
  rw [mul_add B _ R]
  exact add_le_add (hybrid_step ω D hn ha hy hc hx hb (fun s => hf s.record) he pair loss)
    (next ω f B hb hf)

theorem segment_start (h : segment N D n 1 X E) : interiorLaw N n D X E := by
  intro ω f B hb hf
  simpa only [hybrid_start] using h ω f B hb hf

theorem segment.mono {R : ℝ} (h : segment N D n A X E) (e : E ≤ R) : segment N D n A X R :=
  fun ω f B hb hf => (h ω f B hb hf).trans (mul_le_mul_of_nonneg_left e hb)

/-- Any chain of local comparisons can be used. Earlier count restrictions
need not be carried forward. Each comparison reattaches the actual suffix. -/
theorem segment_chain (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (J : ℕ) (Y C : ℕ → ℕ) (E : ℕ → ℝ) {δ : ℝ} (he : ∀ j, 0 ≤ E j)
    (hy : ∀ j ≤ J, 1 ≤ Y j) (hx : Y J ≤ X)
    (order : ∀ j < J, Y j ≤ Y (j+1) ∧ Y (j+1) ≤ C j ∧ C j ≤ X)
    (pairs : ∀ j < J, ∀ m, m ∣ n → P m → pairBound N D m (Y j) (Y (j+1)) (C j) (E j))
    (last : ∀ m, m ∣ n → P m → lastBound N D m (Y J) X (E J))
    (loss : ∀ j ≤ J, ∑ u ∈ words 1 (Y j) with ¬ P (after n u), mass 1 (Y j) u ≤ δ) :
    segment N D n (Y 0) X (∑ j ∈ range (J+1), (E j + 2 * δ)) := by
  induction J generalizing Y C E with
  | zero =>
    rw [sum_range_one]
    exact fun ω _ _ hb hf => hybrid_end ω D hn (hy _ le_rfl) hx hb hf (he _) last (loss _ le_rfl)
  | succ j ih =>
    have aux := ih (fun i => Y (i+1)) (fun i => C (i+1)) (fun i => E (i+1))
      (fun _ => he _) (fun _ h => hy _ (Nat.succ_le_succ h)) hx
      (fun i h => order _ (Nat.succ_lt_succ h)) (fun i h => pairs _ (Nat.succ_lt_succ h))
      last (fun _ h => loss _ (Nat.succ_le_succ h))
    obtain ⟨a,b,c⟩ := order 0 (Nat.succ_pos _)
    rw [sum_range_succ', add_comm]
    exact segment_step hn (hy 0 (Nat.zero_le _)) a b c (he 0) (pairs _ (Nat.succ_pos _))
      (loss 0 (Nat.zero_le _)) aux

end

end Paper
end PierceResidues
