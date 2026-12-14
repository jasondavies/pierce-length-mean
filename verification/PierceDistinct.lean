module

public import PierceLeads

/-!
# Cancellation for distinct last digits (Lemma 3.4)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical ComplexConjugate

noncomputable section

variable {B a b d k R U : ℕ} {T ξ X Y c : ℝ}

theorem cs_growth {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {p q r : ℝ}
    (ht : 0 < T) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ growth T p * X^2)
    (hg : ∑ i ∈ s, g i ^ 2 ≤ growth T q * Y^2)
    (he : p + q ≤ 2*r) :
    ∑ i ∈ s, f i * g i ≤ growth T r * (X*Y) := by
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans
    ((mul_le_mul hf hg (by positivity) (mul_nonneg (growth_pos ..).le (sq_nonneg _))).trans ?_))
    (mul_nonneg (growth_pos ..).le (mul_nonneg hx hy))
  rw [mul_mul_mul_comm, growth_mul, mul_pow, growth_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right ((growth_le ht).mpr (by simpa)) (by positivity)

namespace Leads

variable (L : Leads ξ T B R X) (M : Leads ξ T B U Y)

def cross (d a b : ℕ) := if a = b then (0:ℝ) else ‖pairing (L.term a d) (M.term b d)‖

theorem cross_nonneg (d a b : ℕ) : 0 ≤ L.cross M d a b :=
  ite_nonneg le_rfl (norm_nonneg _)

theorem absent_left (ha : a ∈ L.s) (ht : a ∉ L.active d) : L.cross M d a b = 0 := by
  have he : L.z a d = 0 := by_contra fun h => ht (mem_filter.mpr ⟨ha,h⟩)
  simp [cross,term,he,pairing]

theorem absent_right (hb : b ∈ M.s) (ht : b ∉ M.active d) : L.cross M d a b = 0 := by
  have he : M.z b d = 0 := by_contra fun h => ht (mem_filter.mpr ⟨hb,h⟩)
  simp [cross,term,he,pairing]

def testPrice (a d : ℕ) := survey ξ T (row (L.f a) d)

def basePrice (q : ℕ → ∀ d, ℕ → Row d) (a d : ℕ) := account ξ T (row (L.f a) d) (q a d)

structure Split (q : ℕ → ∀ d, ℕ → Row d) : Prop where
  sum : ∀ a ∈ L.s, ∀ d ∈ Icc 1 B, (∑ k ∈ previous ξ T d, q a d k) = row (L.f a) d
  phase : ∀ a ∈ L.s, ∀ d ∈ Icc 1 B, ∀ k ∈ previous ξ T d, phased k (q a d k)
  cost : ∀ a ∈ L.s, (∑ d ∈ Icc 1 B, ∑ k ∈ previous ξ T d, powerRow (q a d k)) ≤
    growth T (60*ξ) * X^2

theorem split : ∃ q, L.Split q := by
  choose! q hs hp he using fun a ha => (L.prior a ha).split
  exact ⟨q,hs,hp,he⟩

variable {q w : ℕ → ∀ d, ℕ → Row d}

theorem costs (h : Scale ξ T) (hb : log B ≤ T^50) (hq : L.Split q) :
    (∑ d ∈ Icc 1 B, L.priceSum (L.basePrice q) d ^ 2) ≤
      growth T (0.0011 + (gamma ξ + 115*ξ)) * X^2 ∧
    (∑ d ∈ Icc 1 B, L.priceSum L.testPrice d ^ 2) ≤
      growth T (0.0011 + (gamma ξ + -0.0064)) * X^2 :=
  ⟨L.price_total h hb _ (fun _ _ => account_nonneg ..)
    (fun a ha => account_max h hb (L.prior a ha) (hq.cost a ha)),
    L.price_total h hb _ (fun _ _ => survey_nonneg ..) (fun a ha => (L.prior a ha).proj)⟩

theorem single (h : Scale ξ T) (hd : d ∈ Icc 1 B) (hq : L.Split q)
    (ha : a ∈ L.active d) (hb : b ∈ M.active d) (w : ℕ → ∀ d, ℕ → Row d) :
    L.cross M d a b ≤ L.price (L.basePrice q) a d * M.price M.testPrice b d +
      L.price L.testPrice a d * M.price (M.basePrice w) b d := by
  obtain ⟨dp,db⟩ := mem_Icc.mp hd
  have hm : source a d ∈ Icc 1 B := mem_Icc.mpr
    ⟨source_pos a dp,(source_le ..).trans db⟩
  obtain ⟨ha,za⟩ := mem_filter.mp ha
  obtain ⟨hb,zb⟩ := mem_filter.mp hb
  rw [cross]
  split
  · exact add_nonneg (mul_nonneg (price_nonneg ..) (price_nonneg ..))
      (mul_nonneg (price_nonneg ..) (price_nonneg ..))
  · next ne =>
    have hp := project_pair h dp (L.last _ ha _ dp za) (M.last _ hb _ dp zb) ne
      (row (L.f a) (source a d)) (row (M.f b) (source b d)) (q a _) (w b _)
      (hq.sum a ha _ hm) (hq.phase a ha _ hm)
    rw [term, term, pairing_smul, norm_mul, norm_mul, Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ‖L.z a d‖ * ‖M.z b d‖)).trans
      (le_of_eq ?_)
    unfold price basePrice testPrice
    ring

theorem cross_sum (h : Scale ξ T) (hd : d ∈ Icc 1 B) (hq : L.Split q)
    (w : ℕ → ∀ d, ℕ → Row d) :
    ∑ a ∈ L.s, ∑ b ∈ M.s, L.cross M d a b ≤
      L.priceSum (L.basePrice q) d * M.priceSum M.testPrice d +
      L.priceSum L.testPrice d * M.priceSum (M.basePrice w) d := by
  have sub : L.active d ⊆ L.s := filter_subset ..
  have sub' : M.active d ⊆ M.s := filter_subset ..
  rw [← sum_subset sub (f := fun a => ∑ b ∈ M.s, L.cross M d a b)
    (fun a ha ht => sum_eq_zero fun _ _ => L.absent_left M ha ht)]
  simp only [priceSum, sum_mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_subset sub' (f := fun b => L.cross M d a b) (fun b hb ht => L.absent_right M hb ht)]
  exact sum_le_sum fun b hb => L.single M h hd hq ha hb w

theorem distinct (h : Scale ξ T) (hb : log B ≤ T^50) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    ∑ d ∈ Icc 1 B, ∑ a ∈ L.s, ∑ b ∈ M.s, L.cross M d a b ≤
      growth T (-0.001) * (X*Y) := by
  obtain ⟨q,hq⟩ := L.split
  obtain ⟨w,hw⟩ := M.split
  obtain ⟨h1,h2⟩ := L.costs h hb hq
  obtain ⟨h3,h4⟩ := M.costs h hb hw
  refine le_trans (sum_le_sum fun d hd => L.cross_sum M h hd hq w) ?_
  rw [sum_add_distrib]
  refine (add_le_add (cs_growth (r := -0.0015) h.time hx hy h1 h4 ?_)
    (cs_growth (r := -0.0015) h.time hx hy h2 h3 ?_)).trans ?_
  · linarith [h.small,h.sizes.1,h.sizes.2]
  · linarith [h.small,h.sizes.1,h.sizes.2]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h.add_growth
      (by linarith [h.small,h.sizes.1,h.sizes.2])
      (by linarith [h.small,h.sizes.1,h.sizes.2])) (mul_nonneg hx hy)

end Leads

end

end Paper
end PierceResidues
