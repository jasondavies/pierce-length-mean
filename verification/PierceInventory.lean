module

public import PierceExtract
public import PierceScales

/-!
# Counting histograms by a geometric series

Only whole cells need be considered. On applying exponential weights
a histogram is a product of one variable per cell with a convergent
geometric sum. This avoids estimates on binomial coefficients.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {D A C i j : ℕ} {s : Finset ℕ} {K : Finset (Finset ℕ)} {a b t : ℝ}

theorem geom_exp (ha : 0 < a) (C : ℕ) :
    ∑ i ∈ range C, exp (-a*i) ≤ 1 / (1-exp (-a)) := by
  have h : exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [mul_comm (-a), exp_nat_mul]
  rw [geom_sum_eq h.ne]
  rw [div_le_iff_of_neg (by linarith)]
  rw [show exp (-a)-1 = -(1-exp (-a)) by ring, mul_neg, div_mul_cancel₀ _ (by linarith)]
  linarith [show 0 < exp (-a)^C by positivity]

theorem hist_support (hd : 2 ≤ D) {u : Finset ℕ} (hu : u ∈ words (D^i) (D^j))
    (k : ℕ) (hk : k ∉ Ico i j) : hist D u k = 0 := by
  rw [hist, card_eq_zero, filter_eq_empty_iff]
  intro d h he
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_words.mp hu h)
  have h0 : 0 < D := by omega
  have hp : 0 < d := (Nat.one_le_pow _ _ h0).trans l
  have b := Nat.log_mono_right (b := D) l
  rw [Nat.log_pow hd, he] at b
  exact hk (mem_Ico.mpr ⟨b, he ▸ Nat.log_lt_of_lt_pow hp.ne' r⟩)

theorem hist_sum (hd : 2 ≤ D) {u : Finset ℕ} (hu : u ∈ words (D^i) (D^j)) :
    ∑ k ∈ Ico i j, hist D u k = u.card := by
  symm
  refine card_eq_sum_card_fiberwise (f := Nat.log D) ?_
  intro d h
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_words.mp hu h)
  have h0 : 0 < D := by omega
  have hp : 0 < d := (Nat.one_le_pow _ _ h0).trans l
  have b := Nat.log_mono_right (b := D) l
  rw [Nat.log_pow hd] at b
  exact mem_Ico.mpr ⟨b, Nat.log_lt_of_lt_pow hp.ne' r⟩

theorem geometric_inventory (ha : 0 < a) (s : Finset ℕ) (C : ℕ) :
    (∑ f ∈ Fintype.piFinset (fun _ : ↥s => range (C+1)),
        exp (-a * ∑ i : ↥s, (f i:ℝ))) ≤ (1/(1-exp (-a))) ^ s.card := by
  simp only [mul_sum, exp_sum]
  rw [← prod_univ_sum (fun _ : ↥s => range (C+1)) (fun _ (i : ℕ) => exp (-a*i))]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun _ _ => geom_exp ha (C+1))).trans ?_
  simp

theorem inventory (hd : 2 ≤ D) (ha : 0 < a) (h : K ⊆ words (D^i) (D^j))
    (hu : ∀ u ∈ K, (u.card:ℝ) ≤ b) :
    ((K.image (hist D)).card:ℝ) ≤ exp (a*b) * (1/(1-exp (-a))) ^ (j-i) := by
  let s := Ico i j
  let f (k : Histogram) : ↥s → ℕ := fun x => k x
  have hm (k : Histogram) (hk : k ∈ K.image (hist D)) :
      (∀ i, k i ≤ D^j) ∧ (∀ i ∉ s, k i = 0) ∧ (∑ i : ↥s, (k i : ℝ)) ≤ b := by
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hk
    refine ⟨hist_bounded _ (h hu'), hist_support hd (h hu'), ?_⟩
    have e : ∑ i : ↥s, hist D u i = u.card := by
      rw [← hist_sum hd (h hu'), ← sum_attach (Ico i j)]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext; simp [s]
    rw [← Nat.cast_sum, e]
    exact hu u hu'
  have inj : Set.InjOn f ↑(K.image (hist D)) := by
    intro k hk l hl he
    funext r
    by_cases hr : r ∈ s
    · exact congrFun he ⟨r,hr⟩
    rw [(hm k hk).2.1 r hr, (hm l hl).2.1 r hr]
  have hg := geometric_inventory ha s (D^j)
  rw [show s.card = j-i from Nat.card_Ico _ _] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [mul_sum, ← mul_one ((K.image (hist D)).card:ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum_of_injOn f inj ?_ ?_ (fun _ _ _ => by positivity)
  · intro k hk
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hk
    exact Fintype.mem_piFinset.mpr fun x => mem_range.mpr (Nat.lt_succ_of_le ((hm _ hu').1 x))
  · intro k hk
    rw [← exp_add, one_le_exp_iff, neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hm _ hk).2.2 ha.le)


def Spacious (D : ℕ) : Prop :=
  2 ≤ D ∧ log (1 / (1-exp (-0.00001))) ≤ 0.00003 * log D

theorem spacious_eventually : ∀ᶠ D : ℕ in atTop, Spacious D := by
  filter_upwards [eventually_ge_atTop 2, logN_top.eventually
    (slow_constant (by norm_num : (0:ℝ) < 0.00003) (log (1/(1-exp (-0.00001)))))]
    with D hd hx
  exact ⟨hd,hx⟩

theorem hist_inventory (hd : Spacious D) (hi : i ≤ j) (h : K ⊆ words (D^i) (D^j))
    (hu : ∀ u ∈ K, (u.card:ℝ) ≤ 1.30 * width (D^i) (D^j)) :
    ((K.image (hist D)).card : ℝ) ≤ exp (0.00005 * width (D^i) (D^j)) := by
  refine (inventory hd.1 (by norm_num : (0:ℝ) < 0.00001) h hu).trans ?_
  have p : 0 < 1-exp (-0.00001) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  rw [← Real.log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_pow]
  have hw : width (D^i) (D^j) = level D (j-i) := by
    rw [width, level_eq, level_eq, level, level, level, Nat.cast_sub hi, sub_mul]
  have b := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α := ℝ) (j-i))
  rw [hw, level]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j-i)) (log_natCast_nonneg D)]

theorem extract_exp {n N Y B : ℕ} (ω : Weight N) (hn : 0 < n)
    (hd : Spacious D) (hi : i ≤ j) (h : K ⊆ words (D^i) (D^j))
    (hu : ∀ u ∈ K, (u.card:ℝ) ≤ 1.30 * width (D^i) (D^j))
    (hb : ∀ u ∈ K, product u ≤ B)
    (p : allPhases B D n Y K (wordCoeff ω (D^i) (D^j)) (exp t)) :
    pairNorm ω D n (D^i) Y (D^j) K ≤ exp (0.00005 * width (D^i) (D^j) + t) := by
  have pd : 0 < D := by have := hd.1; omega
  rw [exp_add]
  exact (extract_bound ω hn (Nat.one_le_pow _ _ pd) h hb p).trans
    (mul_le_mul_of_nonneg_right (hist_inventory hd hi h hu) (exp_pos _).le)

end

end Paper
end PierceResidues
