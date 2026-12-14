module

public import PierceRetain

/-!
# Complex sampling and the transfer of residue norms

The norm squared is the Gram form of the classes. At an output record all
classes have the same denominator. The evaluation error depends on the
absolute coefficient mass weighted by modulus, summed over these records.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {ι : Type*} {n C : ℕ} {B : ℝ}

/-- Real part of the Hermitian Gram form of a finite sum of classes. -/
def gram (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j).re * overlap (x i) (x j)

def density (n : ℕ) (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) (z : ℤ) : ℂ :=
  ∑ i ∈ s, c i * value n (x i) z

def residueNorm (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) : ℝ :=
  Real.sqrt (gram s x c)

theorem density_sq (n : ℕ) (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) (z : ℤ) :
    ‖density n s x c z‖^2 = ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j).re *
      (value n (x i) z * value n (x j) z) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    Complex.normSq_eq_conj_mul_self, density, map_sum, sum_mul_sum]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem complex_sampling (hn : 0 < n) (hc : 0 < C) (s : Finset ι) (x : ι → Cell)
    (c : ι → ℂ) (hx : ∀ i ∈ s, 0 < (x i).modulus)
    (hp : ∀ i ∈ s, Nat.Coprime n (x i).modulus) :
    |(∑ z ∈ sample n C, ‖density n s x c z‖^2) - (n:ℝ)/C * gram s x c| ≤
      (∑ i ∈ s, ‖c i‖ * (x i).modulus)^2 := by
  have eq : (∑ z ∈ sample n C, ‖density n s x c z‖^2) =
      ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j).re *
        ∑ z ∈ sample n C, value n (x i) z * value n (x j) z := by
    simp only [density_sq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq, gram, sq, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
  have b := overlap_discrepancy hn hc (x i) (x j) (hx i hi) (hx j hj) (hp i hi)
  rw [← mul_sum, mul_left_comm ((n:ℝ)/C) (conj (c i) * c j).re, ← mul_sub, abs_mul]
  have e := Complex.abs_re_le_norm (conj (c i) * c j)
  rw [norm_mul, Complex.norm_conj] at e
  exact (mul_le_mul e b (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem sample_norm (hn : 0 < n) (hc : 0 < C) (s : Finset ι) (x : ι → Cell)
    (c : ι → ℂ) (hx : ∀ i ∈ s, 0 < (x i).modulus)
    (hp : ∀ i ∈ s, Nat.Coprime n (x i).modulus) :
    (C:ℝ)/n * ∑ z ∈ sample n C, ‖density n s x c z‖ ≤
      residueNorm s x c + Real.sqrt ((C:ℝ)/n) * ∑ i ∈ s, ‖c i‖ * (x i).modulus := by
  have h := (abs_sub_le_iff.mp (complex_sampling hn hc s x c hx hp)).1
  have b := sub_le_iff_le_add'.mp h
  have e := sample_cauchy hn hc (fun z => ‖density n s x c z‖)
  simp only [abs_norm] at e
  have hd : (0:ℝ) ≤ C / (n:ℝ) := by positivity
  unfold residueNorm
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine e.trans ((mul_le_mul_of_nonneg_left b hd).trans ?_)
  rw [mul_add, ← mul_assoc, show (C:ℝ)/n * (n/C) = 1 by field_simp, one_mul,
    add_sq, mul_pow, Real.sq_sqrt hd]
  have he : gram s x c ≤ Real.sqrt (gram s x c) ^ 2 := by
    by_cases hg : 0 ≤ gram s x c
    · exact (Real.sq_sqrt hg).ge
    · exact (le_of_not_ge hg).trans (sq_nonneg _)
  linarith [show 0 ≤ 2 * Real.sqrt (gram s x c) *
    (Real.sqrt ((C:ℝ)/n) * ∑ i ∈ s, ‖c i‖ * (x i).modulus) by positivity]

theorem sample_test (hn : 0 < n) (hc : 0 < C) (s : Finset ι) (x : ι → Cell)
    (c : ι → ℂ) (hd : ∀ i ∈ s, (x i).den = n)
    (hx : ∀ i ∈ s, 0 < (x i).modulus) (hp : ∀ i ∈ s, Nat.Coprime n (x i).modulus)
    (r : Record) (F : StateTest) (hb : 0 ≤ B) (hf : ∀ s, ‖F s‖ ≤ B) :
    ‖∑ i ∈ s, c i * atom C r (x i) F‖ ≤
      B * (residueNorm s x c + ∑ i ∈ s, Real.sqrt ((C:ℝ)/n) * (x i).modulus * ‖c i‖) := by
  have eq : (∑ i ∈ s, c i * atom C r (x i) F) =
      (C:ℂ)/n * ∑ z ∈ sample n C, density n s x c z * F ⟨r.1, r.2, z.toNat⟩ := by
    simp only [density, sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [atom, hd i hi, mul_left_comm (c i), mul_sum _ _ (c i)]
    exact congrArg ((C:ℂ)/n * ·) (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have e : ∑ i ∈ s, Real.sqrt ((C:ℝ)/n) * (x i).modulus * ‖c i‖ =
      Real.sqrt ((C:ℝ)/n) * ∑ i ∈ s, ‖c i‖ * (x i).modulus := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [eq, e, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_norm hn hc s x c hx hp) hb)
  rw [mul_left_comm B, mul_sum _ _ B]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro z _
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)


/-- Sum over records without paying for their number. -/
def familyNorm {α : Type*} [DecidableEq α] (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) (r : ι → α) : ℝ :=
  ∑ k ∈ s.image r, residueNorm (s.filter fun i => r i = k) x c

theorem sample_family (hc : 0 < C) (s : Finset ι) (x : ι → Cell)
    (c : ι → ℂ) (r : ι → Record) (d : Record → ℕ)
    (hd : ∀ i ∈ s, (x i).den = d (r i)) (hn : ∀ i ∈ s, 0 < (x i).den)
    (hx : ∀ i ∈ s, 0 < (x i).modulus) (hp : ∀ i ∈ s, Nat.Coprime (x i).den (x i).modulus)
    (F : StateTest) (hb : 0 ≤ B) (hf : ∀ s, ‖F s‖ ≤ B) {η : ℝ}
    (cost : ∀ i ∈ s, Real.sqrt ((C:ℝ)/(x i).den) * (x i).modulus ≤ η) :
    ‖∑ i ∈ s, c i * atom C (r i) (x i) F‖ ≤
      B * (familyNorm s x c r + η * ∑ i ∈ s, ‖c i‖) := by
  have mem : ∀ i ∈ s, r i ∈ s.image r := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to mem, familyNorm, ← sum_fiberwise_of_maps_to mem (fun i => ‖c i‖),
    mul_sum]
  rw [← sum_add_distrib]
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  have hdk (i : ι) (hi : i ∈ s.filter fun i => r i = k) : (x i).den = d k :=
    (hd i (mem_filter.mp hi).1).trans (congrArg d (mem_filter.mp hi).2)
  have pk : 0 < d k := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact (hn j hj).trans_eq (hd j hj)
  have e : (∑ i ∈ s with r i = k, c i * atom C (r i) (x i) F) =
      ∑ i ∈ s with r i = k, c i * atom C k (x i) F :=
    sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]
  rw [e]
  refine (sample_test pk hc _ x c hdk (fun i hi => hx _ (mem_filter.mp hi).1)
      (fun i hi => by rw [← hdk i hi]; exact hp _ (mem_filter.mp hi).1) k F hb hf).trans ?_
  rw [mul_sum _ _ η]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum ?_) _) hb
  intro i hi
  rw [← hdk i hi]
  exact mul_le_mul_of_nonneg_right (cost _ (mem_filter.mp hi).1) (norm_nonneg _)

theorem cost_uniform {u : Finset ℕ} {x : Cell} (hn : 0 < n) (h : Admissible n u x)
    (C : ℕ) :
    Real.sqrt ((C:ℝ)/x.den) * x.modulus ≤ Real.sqrt ((C:ℝ)/n) * product u := by
  have hd : 0 < x.den := h.1.symm ▸ after_pos hn u
  have hg := gain_pos hn u
  have e : (gain n u : ℝ) * x.den = n := by rw [h.1]; exact_mod_cast gain_mul_after n u
  have a : (gain n u:ℝ) * x.modulus ≤ product u := by exact_mod_cast modulus_times_gain h
  have hh : (1:ℝ) ≤ gain n u := by exact_mod_cast hg
  have b : (C:ℝ) / x.den = (C:ℝ) / n * gain n u := by rw [← e]; field_simp
  rw [b, Real.sqrt_mul (by positivity), mul_assoc]
  have b' : Real.sqrt (gain n u:ℝ) ≤ gain n u := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right b'
    (by positivity)).trans a) (by positivity)

abbrev Term := Finset ℕ × Bool

def terms (K : Finset (Finset ℕ)) := K ×ˢ (univ : Finset Bool)
def cells (n Y : ℕ) (i : Term) := if i.2 then second n Y i.1 else residue n i.1
def records (D n : ℕ) (i : Term) := record n D i.1
def coeffs {N : ℕ} (ω : Weight N) (A C : ℕ) (i : Term) : ℂ :=
  if i.2 then -((mass A C i.1 : ℂ) * ω (product i.1)) else (mass A C i.1 : ℂ) * ω (product i.1)

def pairNorm {N : ℕ} (ω : Weight N) (D n A Y C : ℕ) (K : Finset (Finset ℕ)) :=
  familyNorm (terms K) (cells n Y) (coeffs ω A C) (records D n)

variable {N D A Y : ℕ} {K : Finset (Finset ℕ)} {δ η : ℝ}

theorem terms_admissible (hn : 0 < n) (ha : 1 ≤ A) (hs : K ⊆ words A C)
    (Y : ℕ) {i : Term} (hi : i ∈ terms K) :
    Admissible n i.1 (cells n Y i) := by
  have h := product_pos (words_sub ha (hs (mem_product.mp hi).1))
  rw [cells]
  split
  · exact second_admissible hn h _
  · exact residue_admissible hn h

theorem coeff_total (ω : Weight N) (ha : 1 ≤ A) (hc : A ≤ C) (hs : K ⊆ words A C) :
    ∑ i ∈ terms K, ‖coeffs ω A C i‖ ≤ 2 := by
  rw [terms, sum_product]
  have b : ∑ u ∈ K, mass A C u ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mass_nonneg _ _ _)).trans (mass_sum ha hc).le
  refine le_trans ?_ (show (∑ u ∈ K, mass A C u) * 2 ≤ 2 by linarith)
  rw [sum_mul]
  refine sum_le_sum fun u hu => ?_
  have h := ω.unit _ (product_pos (words_sub ha (hs hu)))
  simp [coeffs, h, abs_of_nonneg (mass_nonneg A C u), mul_two]

theorem terms_eval (ω : Weight N) (K : Finset (Finset ℕ)) (D n A Y C : ℕ) (F : StateTest) :
    (∑ i ∈ terms K, coeffs ω A C i * atom C (records D n i) (cells n Y i) F) =
      partialExperiment ω D n A C (residue n) K F -
      partialExperiment ω D n A C (second n Y) K F := by
  rw [terms, sum_product, partialExperiment, partialExperiment, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp [coeffs, records, cells]
  ring

theorem residue_transfer (hn : 0 < n) (ha : 1 ≤ A) (hc : A ≤ C)
    (hs : K ⊆ words A C) (he : 0 ≤ η)
    (cost : ∀ u ∈ K, Real.sqrt ((C:ℝ)/n) * product u ≤ η)
    (h : ∀ ω : Weight N, pairNorm ω D n A Y C K ≤ δ) :
    restrictedPair N D n A Y C K (δ + 2 * η) := by
  intro ω F B hb hf
  rw [← terms_eval]
  have ad := fun i hi => terms_admissible hn ha hs Y (i := i) hi
  have b := sample_family (ha.trans hc) (terms K) (cells n Y) (coeffs ω A C) (records D n)
    (fun r => n / r.2) (fun i hi => (ad i hi).1)
    (fun i hi => ((ad i hi).1.symm ▸ after_pos hn i.1))
    (fun i hi => (ad i hi).2.1) (fun i hi => (ad i hi).2.2.1) F hb hf
    (fun i hi => (cost_uniform hn (ad i hi) C).trans (cost i.1 (mem_product.mp hi).1))
  exact b.trans (mul_le_mul_of_nonneg_left (add_le_add (h ω)
    (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (coeff_total ω ha hc hs) he)) hb)

end

end Paper
end PierceResidues
