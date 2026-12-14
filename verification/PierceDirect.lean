module

public import PierceInterior
public import Mathlib.Analysis.Complex.Basic

/-!
# Comparison by retaining words

A one-sided estimate on each retained open cylinder suffices. On adding
a constant, a bounded real test becomes nonnegative. Thus only missing
mass needs to be estimated. This also applies when the test is changed
arbitrarily off the interior endpoints.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real

noncomputable section

variable {A X N : ℕ} {δ η : ℝ} {u : Finset ℕ} {t : Finset (Finset ℕ)}

theorem avg_const {s : Finset ℕ} (hs : 0 < (s.card : ℝ)) (c : ℝ) :
    avg s (fun _ => c) = c := by
  rw [avg, sum_const, nsmul_eq_mul]
  field_simp

theorem avg_add (s : Finset ℕ) (g h : ℕ → ℝ) :
    avg s (fun m => g m + h m) = avg s g + avg s h := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_neg (s : Finset ℕ) (g : ℕ → ℝ) :
    avg s (fun m => -g m) = -avg s g := by simp [avg, neg_div]

theorem model_const (hA : 1 ≤ A) (hX : A ≤ X) (c : ℝ) :
    model A X (fun _ => c) = c := by
  rw [model, ← sum_mul, mass_sum hA hX, one_mul]

theorem model_add (A X : ℕ) (f g : Finset ℕ → ℝ) :
    model A X (fun u => f u + g u) = model A X f + model A X g := by
  simp only [model, mul_add, sum_add_distrib]

theorem model_neg (A X : ℕ) (f : Finset ℕ → ℝ) :
    model A X (fun u => -f u) = -model A X f := by simp [model]

theorem avg_bound {s : Finset ℕ} {f : ℕ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m ∈ s, |f m| ≤ B) : |avg s f| ≤ B := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simpa [avg]
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul s _ B h)

theorem model_bound (hA : 1 ≤ A) (hX : A ≤ X) {f : Finset ℕ → ℝ} {B : ℝ}
    (h : ∀ u ∈ words A X, |f u| ≤ B) : |model A X f| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (model_const hA hX B).le)
  intro u hu
  rw [abs_mul, abs_of_nonneg (mass_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (h u hu) (mass_nonneg _ _ _)

/-- Sum over disjoint open words, dropping the other starts. -/
theorem open_sum_le (g : ℕ → ℝ) (hg : ∀ m ∈ full N, 0 ≤ g m)
    (t : Finset (Finset ℕ)) (X : ℕ) :
    (∑ u ∈ t, ∑ m ∈ openWord N 1 X u, g m) ≤ ∑ m ∈ full N, g m := by
  simp only [openWord, sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _ : openStarts N 1 ⊆ full N) (fun m hm _ => hg m hm))
  intro m hm
  by_cases hi : interior N X m
  · simp only [hi, and_true, sum_ite_eq]
    split
    · exact le_rfl
    · exact hg _ (mem_filter.mp hm).1
  · simpa only [hi, and_false, ↓reduceIte, sum_const_zero] using hg m (mem_filter.mp hm).1

theorem open_lower (hN : 1 ≤ N) (hX : 1 ≤ X) (hu : u ∈ words 1 X)
    (h : (X : ℝ) * product u ≤ δ * N) :
    (1 - δ) * mass 1 X u ≤ ((openWord N 1 X u).card : ℝ) / N := by
  have hp := product_pos (mem_words.mp hu)
  have b := (abs_sub_le_iff.mp (openWord_discrepancy hN le_rfl hX hu)).2
  rw [mass, Nat.cast_one]
  have hd : 1 ≤ δ * N / (X * (product u : ℝ)) := (one_le_div (by positivity)).mpr h
  rw [le_div_iff₀ (by positivity)]
  linarith [show (1 - δ) * (1 / (X * (product u : ℝ))) * N =
      N / (X * (product u : ℝ)) - δ * N / (X * (product u : ℝ)) by ring]

theorem nonneg_test (hN : 1 ≤ N) (hX : 1 ≤ X)
    (keep : Finset ℕ → Prop) [DecidablePred keep]
    (hd : 0 ≤ δ) (hsize : ∀ u ∈ words 1 X, keep u → (X : ℝ) * product u ≤ δ * N)
    (hloss : ∑ u ∈ words 1 X with ¬keep u, mass 1 X u ≤ η)
    (g : ℕ → ℝ) (f : Finset ℕ → ℝ) (hg : ∀ m ∈ full N, 0 ≤ g m)
    (hf : ∀ u ∈ words 1 X, 0 ≤ f u ∧ f u ≤ 2)
    (he : ∀ m ∈ full N, interior N X m → g m = f (digits N X m)) :
    model 1 X f - avg (full N) g ≤ 2 * (δ + η) := by
  let w := words 1 X
  let t := w.filter keep
  have b : ∑ u ∈ t, mass 1 X u * f u ≤
      (∑ u ∈ t, ∑ m ∈ openWord N 1 X u, g m) / N +
        2 * δ * ∑ u ∈ t, mass 1 X u := by
    rw [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨hw, hk⟩ := mem_filter.mp hu
    have e : ∑ m ∈ openWord N 1 X u, g m = (openWord N 1 X u).card * f u := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨ha, heq, hi⟩ := mem_filter.mp hm
      rw [he m (mem_filter.mp ha).1 hi, heq]
    rw [e, ← div_eq_mul_inv, mul_div_right_comm]
    have lo := open_lower hN hX hw (hsize u hw hk)
    linarith [mul_le_mul_of_nonneg_right lo (hf _ hw).1,
      mul_le_mul_of_nonneg_left (hf _ hw).2 (mul_nonneg hd (mass_nonneg 1 X u))]
  have sum_le : ∑ u ∈ t, mass 1 X u ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mass_nonneg _ _ _)).trans
      (mass_sum le_rfl hX).le
  have miss : ∑ u ∈ w with ¬keep u, mass 1 X u * f u ≤ 2 * η := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hloss (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _ (mem_filter.mp hu).1).2 (mass_nonneg _ _ _)
  have b' := b.trans (add_le_add (div_le_div_of_nonneg_right (open_sum_le g hg t X)
    (by positivity)) (mul_le_of_le_one_right (by positivity) sum_le))
  rw [model, avg, full_card, ← sum_filter_add_sum_filter_not _ keep]
  unfold t w at b'
  unfold w at miss
  linarith


/-- Both signs of a bounded test are obtained by translation into [0,2]. -/
theorem retain_words (hN : 1 ≤ N) (hX : 1 ≤ X)
    (keep : Finset ℕ → Prop) [DecidablePred keep]
    (hd : 0 ≤ δ) (hsize : ∀ u ∈ words 1 X, keep u → (X : ℝ) * product u ≤ δ * N)
    (hloss : ∑ u ∈ words 1 X with ¬keep u, mass 1 X u ≤ η)
    (g : ℕ → ℝ) (f : Finset ℕ → ℝ) (hg : ∀ m ∈ full N, |g m| ≤ 1)
    (hf : ∀ u ∈ words 1 X, |f u| ≤ 1)
    (he : ∀ m ∈ full N, interior N X m → g m = f (digits N X m)) :
    |avg (full N) g - model 1 X f| ≤ 2 * (δ + η) := by
  have pos : 0 < ((full N).card : ℝ) := by rw [full_card]; positivity
  have aux (g' : ℕ → ℝ) (f' : Finset ℕ → ℝ) (hg' : ∀ m ∈ full N, |g' m| ≤ 1)
      (hf' : ∀ u ∈ words 1 X, |f' u| ≤ 1)
      (he' : ∀ m ∈ full N, interior N X m → g' m = f' (digits N X m)) :
      model 1 X f' - avg (full N) g' ≤ 2 * (δ + η) := by
    have b := nonneg_test hN hX keep hd hsize hloss (fun m => g' m + 1) (fun u => f' u + 1)
      (fun m hm => by linarith [(abs_le.mp (hg' m hm)).1])
      (fun u hu => by obtain ⟨l,h⟩ := abs_le.mp (hf' u hu); constructor <;> linarith)
      (fun m hm h => congrArg (· + 1) (he' m hm h))
    rw [model_add, avg_add, model_const le_rfl hX, avg_const pos] at b
    linarith
  refine abs_sub_le_iff.mpr ⟨?_, aux g f hg hf he⟩
  have b := aux (fun m => -g m) (fun u => -f u) (fun m h => by simpa using hg m h)
    (fun u h => by simpa using hf u h) (fun m hm h => congrArg Neg.neg (he m hm h))
  rw [model_neg, avg_neg] at b
  linarith

/-- An upper tail obtained at z = 2. No rounding of the threshold is needed. -/
theorem large_word_mass (hX : 1 ≤ X) (b : ℝ) :
    ∑ u ∈ words 1 X with ¬((u.card : ℝ) ≤ b), mass 1 X u ≤
      Real.exp (Real.log (X : ℝ) - b/2) := by
  have hlog : 1/2 ≤ Real.log 2 :=
    by linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  rw [Real.exp_sub, le_div_iff₀ (by positivity), sum_mul]
  have hmu := (mu_bounds le_rfl hX).2
  rw [Nat.cast_one, Real.log_one, sub_zero] at hmu
  have aux := (moment le_rfl hX (z := 2) (by norm_num)).trans
    (Real.exp_le_exp.mpr (by linarith : ((2:ℝ)-1)*mu 1 X ≤ Real.log X))
  refine le_trans ?_ aux
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun u _ _ => mul_nonneg (mass_nonneg _ _ _) (by positivity)))
  intro u hu
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg _ _ _)
  have h : b < u.card := lt_of_not_ge (mem_filter.mp hu).2
  have e : (2 : ℝ)^u.card = Real.exp ((u.card : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) u.card)]

theorem word_log (hX : 1 ≤ X) (hu : u ∈ words 1 X) :
    Real.log ((X : ℝ) * product u) ≤ (1 + u.card : ℝ) * Real.log X := by
  have hp := product_pos (mem_words.mp hu)
  have b : (product u : ℝ) ≤ (X : ℝ)^u.card := by exact_mod_cast product_le (mem_words.mp hu)
  rw [Real.log_mul (by positivity) (by positivity), add_mul, one_mul, ← Real.log_pow]
  exact add_le_add_right (Real.log_le_log (by positivity) b) _

/-- Use a product cutoff exp(L/2 + x). The resulting error has no
polynomial factor as long as the log cutoff x satisfies 16x² ≤ L. -/
theorem direct_error {L x : ℝ} (hx : 1/2 ≤ x) (h : 16 * x^2 ≤ L) :
    x - L/2 ≤ -(L / x) / 8 ∧ x - L / (2*x) / 2 ≤ -(L / x) / 8 := by
  have p : 0 < x := by linarith
  have h1 : 2 * x - 1 ≥ 0 := by linarith
  have h2 : 0 ≤ L := by nlinarith
  constructor
  · field_simp
    nlinarith [mul_nonneg h1 h2]
  · field_simp
    nlinarith

theorem direct_size {L : ℝ} (hN : 1 ≤ N) (hX : 2 ≤ X) (hu : u ∈ words 1 X)
    (he : L = Real.log N)
    (hk : (u.card : ℝ) ≤ L / (2 * Real.log X)) :
    (X : ℝ) * product u ≤ Real.exp (Real.log X - L/2) * N := by
  have h := product_pos (mem_words.mp hu)
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * Real.log X)).mp hk
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  linarith [word_log (by omega : 1 ≤ X) hu]

def directCost (L x : ℝ) := 4 * Real.exp (-(L / x) / 8)

/-- The small-cutoff comparison with an arbitrary bounded modification on
non-interior outputs. This implies both the word law and termination bounds. -/
theorem direct (hN : 1 ≤ N) (hX : 2 ≤ X) (h : 16 * Real.log (X : ℝ)^2 ≤ Real.log N)
    (g : ℕ → ℝ) (f : Finset ℕ → ℝ) (hg : ∀ m ∈ full N, |g m| ≤ 1)
    (hf : ∀ u ∈ words 1 X, |f u| ≤ 1)
    (he : ∀ m ∈ full N, interior N X m → g m = f (digits N X m)) :
    |avg (full N) g - model 1 X f| ≤ directCost (Real.log N) (Real.log X) := by
  have hx : 1 ≤ X := by omega
  have hl : 1/2 ≤ Real.log X := by
    have h2 : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
    exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  let b := Real.log N / (2 * Real.log X)
  refine (retain_words hN hx (fun u => (u.card : ℝ) ≤ b)
    (Real.exp_pos _).le (fun u hu => direct_size hN hX hu rfl)
    (large_word_mass hx b) g f hg hf he).trans ?_
  obtain ⟨l, r⟩ := direct_error hl h
  unfold directCost b
  linarith [Real.exp_le_exp.mpr l, Real.exp_le_exp.mpr r]

theorem direct_words (hN : 1 ≤ N) (hX : 2 ≤ X) (h : 16 * Real.log (X : ℝ)^2 ≤ Real.log N) :
    distanceLE (fun f => avg (full N) (fun m => f (digits N X m))) (model 1 X)
      (directCost (Real.log N) (Real.log X)) := fun _ hf =>
  direct hN hX h _ _ (fun _ _ => hf _) (fun _ _ => hf _) (fun _ _ _ => rfl)

theorem direct_termination (hN : 1 ≤ N) (hX : 2 ≤ X)
    (h : 16 * Real.log (X : ℝ)^2 ≤ Real.log N) :
    terminated N X (full N) ≤ directCost (Real.log N) (Real.log X) := by
  have e := direct hN hX h (fun m => if (cut N X m).2 = 0 then 1 else 0) (fun _ => 0)
    (fun _ _ => by split <;> simp) (fun _ _ => by simp) (fun m _ hi => by simp [hi.1.ne'])
  rw [model_const le_rfl (by omega), sub_zero] at e
  exact (le_abs_self _).trans e

end

end Paper
end PierceResidues
