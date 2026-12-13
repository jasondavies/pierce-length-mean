module

public import PierceFourier

/-!
# The equal-digit contribution and the final norm iteration

Section 4, with the inputs to the iteration displayed in `Bounds`.
The required operator estimates are hypotheses of `Bounds.decay`.
-/

@[expose] public section

namespace PierceResidues.Fourier

open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section

variable {A I E : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Off-diagonal sum on the digit index, preserving the order of pairs. -/
def cross (u v : A → E) : ℝ :=
  ∑ a, ∑ b ∈ univ.erase a, ‖inner ℂ (u a) (v b)‖

theorem norm_sq_cross (u : A → E) :
    ‖∑ a, u a‖ ^ 2 ≤ (∑ a, ‖u a‖ ^ 2) + cross u u := by
  have hi (x : E) : ‖x‖ ^ 2 = (inner ℂ x x).re := by
    simp [pow_two]
  rw [hi, sum_inner, Complex.re_sum, cross, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [inner_sum, Complex.re_sum, ← add_sum_erase _ _ (mem_univ a), ← hi]
  exact add_le_add_right (sum_le_sum fun b _ => Complex.re_le_norm _) _

def blend (v : I → A → E) (c : I → ℂ) (a : A) : E := ∑ i, c i • v i a

theorem cross_blend (v : I → A → E) (c : I → ℂ) (w : I → ℝ)
    (h : ∀ i j, cross (v i) (v j) ≤ w i * w j) :
    cross (blend v c) (blend v c) ≤ (∑ i, ‖c i‖ * w i)^2 := by
  have ha (a b : A) :
      ‖inner ℂ (blend v c a) (blend v c b)‖ ≤
        ∑ i, ∑ j, (‖c i‖ * ‖c j‖) * ‖inner ℂ (v i a) (v j b)‖ := by
    rw [blend, blend, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    refine (norm_sum_le (E := ℂ) _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le (E := ℂ) _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_conj, mul_assoc, mul_left_comm]
  unfold cross
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => ha a b).trans ?_
  have rearr (g : A → A → I → I → ℝ) :
      (∑ a, ∑ b ∈ univ.erase a, ∑ i, ∑ j, g a b i j) =
        ∑ i, ∑ j, ∑ a, ∑ b ∈ univ.erase a, g a b i j := by
    simp_rw [show ∀ a, (∑ b ∈ univ.erase a, ∑ i, ∑ j, g a b i j) =
        ∑ i, ∑ j, ∑ b ∈ univ.erase a, g a b i j from fun a => by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [rearr, pow_two, sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [← mul_sum]
  rw [mul_mul_mul_comm ‖c i‖]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity : 0 ≤ ‖c i‖ * ‖c j‖)

/-- The square-root step from (3.10) to (4.14). The coefficients can
repeat. The bound for the diagonal is summed after the rows are combined. -/
theorem ordered_plus (v : I → A → E) (c : I → ℂ) (w : I → ℝ) (D : ℝ)
    (h : ∀ i j, cross (v i) (v j) ≤ w i * w j)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D)
    (hd : ∑ a, ‖blend v c a‖ ^ 2 ≤ D^2) :
    ‖∑ a, blend v c a‖ ≤ D + ∑ i, ‖c i‖ * w i := by
  have hs : 0 ≤ ∑ i, ‖c i‖ * w i := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hw i)
  have hb := (norm_sq_cross (blend v c)).trans (add_le_add hd (cross_blend v c w h))
  refine le_of_sq_le_sq ?_ (add_nonneg hD hs)
  rw [add_sq]
  linarith [mul_nonneg hD hs]

/-- Deduction of the one-step estimate (4.12) using separate bounds
on the missing operators and the change of the diagonal. -/
theorem ordered_recurrence {R : Type*} [Fintype R] [DecidableEq R]
    (v : I → A → E) (c : R → ℂ) (out : I → R) (w : I → ℝ) (D D' : ℝ)
    (u : E) (b d : R → ℝ)
    (h : ∀ i j, cross (v i) (v j) ≤ w i * w j)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D)
    (hd : ∑ a, ‖blend v (c ∘ out) a‖ ^ 2 ≤ D^2)
    (hmissing : ‖u - ∑ a, blend v (c ∘ out) a‖ ≤ ∑ r, ‖c r‖ * b r)
    (hchange : D ≤ D' + ∑ r, ‖c r‖ * d r) :
    ‖u‖ ≤ D' + ∑ r, ‖c r‖ * (b r + d r + ∑ i with out i = r, w i) := by
  classical
  have hi := ordered_plus v (c ∘ out) w D h hw hD hd
  have ht := norm_sub_norm_le u (∑ a, blend v (c ∘ out) a)
  have he : (∑ r, ‖c r‖ * ∑ i with out i = r, w i) = ∑ i, ‖(c ∘ out) i‖ * w i := by
    simp only [sum_filter, mul_sum, mul_ite, mul_zero, Function.comp_apply]
    rw [sum_comm]
    simp
  simp only [mul_add, sum_add_distrib, he]
  linarith

section Geometric

/-- The estimate is uniform for both choices of σ in Proposition 4.1. -/
theorem shift_bound (j a : ℕ) (σ : ℝ) (hs : (3:ℝ)/4 ≤ σ)
    (ha : a ≤ 3) (ha' : a ≤ j) : σ^(j-a) ≤ 3*σ^j := by
  have hp : 0 < σ := by linarith
  have hb : (1:ℝ) ≤ 3*σ^a := by
    have hab := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)/4) hs a
    interval_cases a <;> norm_num at hab <;> linarith
  calc
    _ ≤ (3*σ^a)*σ^(j-a) := le_mul_of_one_le_left (by positivity) hb
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ha']

theorem ordered_sum (j : ℕ) (σ : ℝ) (hs : (3:ℝ)/4 ≤ σ) :
    (∑ k ∈ range (j+1), (√(1/2:ℝ))^k * σ^(j-k)) ≤ 20 * σ^j := by
  have hp : 0 < σ := by linarith
  have hh : √(1/2:ℝ) ≤ 19/20 * σ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 19/20))
    rw [Real.sqrt_le_iff]
    norm_num
  have he : ∑ k ∈ range (j+1), ((19:ℝ)/20)^k ≤ 20 := by
    have h := geom_sum_mul ((19:ℝ)/20) (j+1)
    linarith [show (0:ℝ) ≤ (19/20:ℝ)^(j+1) by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ σ^j))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh k)
    (by positivity : 0 ≤ σ^(j-k))).trans (le_of_eq ?_)
  have hl : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

/-- Final strong induction, with no small-o terms. A small error in
(4.13) is absorbed independently of how large a count is reached. -/
theorem absorb (J : ℕ) (M V : ℕ → ℝ) (H σ E B : ℝ)
    (hH : 1 ≤ H) (hs : 3/4 ≤ σ) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (he : 256 * H * E ≤ 1)
    (hm : ∀ i ≤ 3, M i ≤ B) (hv0 : V 3 ≤ B)
    (hv : ∀ i ≥ 4, i ≤ J → V i ≤ E * (M (i-2) + M (i-3)) + B*σ^(i-3))
    (h : ∀ j ≥ 3, j ≤ J → M j ≤ ∑ k ∈ range (j-2), H * (√(1/2:ℝ))^k * V (j-k))
    (j : ℕ) (hjJ : j ≤ J) : M j ≤ 128 * H * B * σ^j := by
  have hp : 0 < σ := by linarith
  have hH' : 0 ≤ H := by linarith
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ 3
    · have hj' := shift_bound j j σ hs hj le_rfl
      rw [Nat.sub_self, pow_zero] at hj'
      refine (hm _ hj).trans ?_
      rw [mul_right_comm _ B]
      refine le_mul_of_one_le_left hB ?_
      linarith [mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ σ^j)]
    have hV (i : ℕ) (hlo : 3 ≤ i) (hhi : i ≤ j) : V i ≤ 6*B*σ^i := by
      have hz := shift_bound i 3 σ hs le_rfl hlo
      by_cases hi : i = 3
      · subst i
        rw [Nat.sub_self, pow_zero] at hz
        exact hv0.trans (by nlinarith [mul_le_mul_of_nonneg_left hz hB])
      have aux (a : ℕ) (ha : a ≤ 3) (hpos : 0 < a) : E * M (i-a) ≤ (3/2)*B*σ^i := by
        refine (mul_le_mul_of_nonneg_left (ih (i-a) (by omega) (by omega)) hE).trans ?_
        have hh := mul_le_mul_of_nonneg_right he
          (show 0 ≤ B*σ^(i-a) by positivity)
        have hh' := mul_le_mul_of_nonneg_left
          (shift_bound i a σ hs ha (ha.trans hlo)) hB
        linarith
      refine (hv i (by omega) (by omega)).trans ?_
      rw [mul_add]
      linarith [aux 2 (by decide) (by decide), aux 3 le_rfl (by decide),
        mul_le_mul_of_nonneg_left hz hB]
    refine (h j (by omega) hjJ).trans ?_
    calc
      _ ≤ (H*(6*B)) * ∑ k ∈ range (j-2), (√(1/2:ℝ))^k * σ^(j-k) := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hh := mem_range.mp hk
        refine (mul_le_mul_of_nonneg_left (hV (j-k) (by omega) (by omega))
          (by positivity : 0 ≤ H*(√(1/2:ℝ))^k)).trans (le_of_eq ?_)
        ring
      _ ≤ H*(6*B) * (20 * σ^j) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (ordered_sum j σ hs)) (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
      _ ≤ _ := by linarith [show 0 ≤ H*B*σ^j by positivity]
end Geometric

section Bridge

/-- Pass from the ending estimate with separate cutoffs to the geometric
majorant. The cutoff is allowed to depend on both count and output. -/
theorem weighted_tail {n C : ℕ} (hn : 0 < n) (Y : ℕ → ℕ)
    (hY : ∀ a, 0 < a → Y a ≤ a) (keep : ℕ → Div n → Bool)
    (F : ℕ → ℕ → (Div n → ℝ) → ℝ) (v : ℕ → Div n → ℝ) (J : ℕ)
    (hF : ∀ j R c, 0 ≤ F j R c) (hv : ∀ j r, 0 ≤ v j r)
    (hb : ∀ R c, F 0 R c ≤ ∑ r, v 0 r * |c r|)
    (hi : ∀ j < J, ∀ R c, F (j+1) R c ≤
      (∑ r, v (j+1) r * |c r|) +
       rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
         F j (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r))))
    (R : Div n → ℕ) (H : ℝ)
    (hH : ∀ r : Div n, √(∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ)) *
      √(2*(1+harmonic C)) ≤ H) :
    ∑ t, F J (R t) (Ending.atom t) ≤
      ∑ k ∈ range (J+1), H * (√(1/2:ℝ))^k * ∑ r, v (J-k) r := by
  have ht := ordered_tail hn C Y hY keep F v J hF hv hb hi R
  refine ht.trans (sum_le_sum fun k hk => ?_)
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hpow (a : ℕ) : √((1/2:ℝ)^a) = (√(1/2:ℝ))^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', pow_succ' (√(1/2:ℝ)), Real.sqrt_mul (by norm_num), ih]
  rw [Real.sqrt_mul' _ (by positivity : 0 ≤ (1/2:ℝ)^k), hpow, ← mul_assoc _ _ ((√(1/2:ℝ))^k),
    mul_comm (v _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hH r) (by positivity)) (hv _ _)

theorem ordered_decay {n C : ℕ} (hn : 0 < n) (Y : ℕ → ℕ)
    (hY : ∀ a, 0 < a → Y a ≤ a) (keep : ℕ → Div n → Bool)
    (F : ℕ → ℕ → (Div n → ℝ) → ℝ) (v : ℕ → Div n → ℝ) (J : ℕ)
    (hF : ∀ j R c, 0 ≤ F j R c) (hv : ∀ j r, 0 ≤ v j r)
    (hb : ∀ R c, F 0 R c ≤ ∑ r, v 0 r * |c r|)
    (hi : ∀ j < J, ∀ R c, F (j+1) R c ≤
      (∑ r, v (j+1) r * |c r|) +
       rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
         F j (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r))))
    (R : ℕ → Div n → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j ≤ J, M (j+3) = ∑ t, F j (R j t) (Ending.atom t))
    (H σ E B : ℝ)
    (hH : ∀ r : Div n, √(∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ)) *
      √(2*(1+harmonic C)) ≤ H)
    (hh : 1 ≤ H) (hs : 3/4 ≤ σ) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (he : 256 * H * E ≤ 1)
    (hm : ∀ i ≤ 3, M i ≤ B) (hv0 : ∑ r, v 0 r ≤ B)
    (hV : ∀ i < J, (∑ r, v (i+1) r) ≤ E * (M (i+2) + M (i+1)) + B * σ^(i+1)) :
    M (J+3) ≤ 128 * H * B * σ^(J+3) := by
  refine absorb (J+3) M (fun i => ∑ r, v (i-3) r) H σ E B
    hh hs hE hB he hm hv0 ?_ ?_ (J+3) le_rfl
  · intro i hi' hhi
    have h := hV (i-4) (by omega)
    rw [show i-4+1 = i-3 by omega, show i-4+2 = i-2 by omega] at h
    exact h
  · intro i hi' hhi
    have hle : i-3 ≤ J := by omega
    have h := weighted_tail hn Y hY keep F v (i-3) hF hv hb
      (fun j hj => hi j (hj.trans_le hle)) (R (i-3)) H hH
    rw [← hM _ hle, show i-3+3 = i by omega, show i-3+1 = i-2 by omega] at h
    refine h.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [show i-3-k = i-k-3 by omega]

end Bridge

section Diagonal
variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Complex second moment, defined by the finite Gram matrix of classes.
Each class may enter at a different divisor of the base denominator. -/
def cEnergy (u : ι → Cell) (c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * overlap (u i) (u j)

theorem equal_digit_complex (hn : 0 < n) (u : ι → Cell) (c : ι → ℂ)
    (hd : ∀ i, (u i).den ∣ n) (hc : ∀ i, Nat.Coprime (u i).den (u i).modulus)
    (a : ℕ) (ha : 0 < a) :
    cEnergy (fun i => (u i).step a) c =
      (a : ℂ) / n * ∑ z : Fin n, cEnergy u (fun i => ↑(mult (Nat.gcd (u i).den a) z) * c i) := by
  unfold cEnergy
  rw [sum_comm (s := @univ (Fin n) _) (t := @univ ι _), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := @univ (Fin n) _), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.ofReal (equal_digit hn (u i) (u j) (hd i) (hd j) (hc i) (hc j) a ha)
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum] at h
  rw [h, mul_left_comm, mul_sum]
  refine congrArg (fun z : ℂ => a/n*z) (sum_congr rfl fun z _ => ?_)
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem diagonal_complex {C : ℕ} (hn : 0 < n) (Y : ℕ → ℕ) (R : ℕ)
    (u : Fin C → ι → Cell) (c : Fin C → ι → ℂ)
    (hd : ∀ a i, (u a i).den ∣ n)
    (hc : ∀ a i, Nat.Coprime (u a i).den (u a i).modulus) :
    (∑ a : Fin C, (digitWeight Y R a : ℂ) / a.val *
      cEnergy (fun i => (u a i).step a) (c a)) =
    ∑ e : Fin C × Fin n, (averageWeight (digitWeight Y R) e : ℂ) *
      cEnergy (u e.1) (fun i => ↑(mult (Nat.gcd (u e.1 i).den e.1) e.2) * c e.1 i) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : 0 < a.val
  · rw [equal_digit_complex hn _ _ (hd a) (hc a) _ ha]
    simp only [averageWeight, Complex.ofReal_div, Complex.ofReal_natCast, ← mul_sum]
    rw [← mul_assoc]
    congr 1
    have hne : (a.val : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  · simp [averageWeight, digitWeight, ha]
end Diagonal

section SmallDiagonal
variable {n C : ℕ}

/-- The squared digit weight paid at a fixed removed factor. -/
theorem multiples_weight (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R C h : ℕ) (hh : 0 < h) :
    ∑ a : Fin C, (if h ∣ a.val then digitWeight Y R a else 0) ≤ 1 / (h : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if h ∣ a then digitWeight Y R a else 0)]
  let S := (range R.succ).filter (fun a => a ≠ 0 ∧ h ∣ a)
  rw [← sum_subset (s₁ := range C ∩ S) inter_subset_left (fun a hc ha => by
    by_cases h' : h ∣ a
    · have ht : ¬ (0 < a ∧ a < R) := by
        rintro ⟨hp,hr⟩
        exact ha (mem_inter.mpr ⟨hc, mem_filter.mpr ⟨mem_range.mpr (by omega), hp.ne', h'⟩⟩)
      simp [digitWeight, ht]
    · simp [h'])]
  by_cases ht : R = 0
  · simp [digitWeight, ht]
  have hp : 0 < R := Nat.pos_of_ne_zero ht
  have hw (a : ℕ) : (if h ∣ a then digitWeight Y R a else 0) ≤ 1/(R:ℝ) := by
    split
    · by_cases hl : a < R
      · refine (digitWeight_bounds Y hY R a).2.1.trans ?_
        have lt : (a:ℝ) < R := by exact_mod_cast hl
        field_simp
        exact lt.le
      · simp [digitWeight, hl]
    · positivity
  refine (sum_le_sum fun a _ => hw a).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)).trans ?_
  rw [sum_const, nsmul_eq_mul, show S.card = R/h from Nat.card_multiples' R h]
  have hdiv : ((R/h : ℕ) : ℝ) * (h : ℝ) ≤ R := by exact_mod_cast Nat.div_mul_le_self R h
  field_simp
  linarith

/-- One row and one possible gcd cost 1/h in norm. Only norm bounds on
the incoming vector are needed, so its cutoff may vary with the digit. -/
theorem single_diagonal (hn : 0 < n) (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R : ℕ) (h : ℕ) (hd : h ∣ n) (u : Fin C → ℝ)
    (hz : ∀ a, ¬h ∣ a.val → u a = 0)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ a, |u a| ≤ B) :
    rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
      mult h e.2 * u e.1) ≤ B / (h : ℝ) := by
  have hh := Nat.pos_of_dvd_of_pos hd hn
  unfold rms
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fintype.sum_prod_type]
  have ha (a : Fin C) :
      (∑ z : Fin n, averageWeight (digitWeight Y R) (a,z) * (mult h z * u a)^2) =
      digitWeight Y R a * (u a)^2 / h := by
    simp only [averageWeight, mul_pow, mult_sq, ← mul_sum, ← sum_mul, divisible_sum hn hd]
    field_simp
  simp only [ha]
  calc
    _ ≤ ∑ a : Fin C, (if h ∣ a.val then digitWeight Y R a else 0) * B^2 / h := by
      refine sum_le_sum fun a _ => ?_
      split
      · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (digitWeight_bounds Y hY R a).1) (by positivity)
        simpa using pow_le_pow_left₀ (abs_nonneg (u a)) (hu a) 2
      next h' => simp [hz a h']
    _ ≤ _ := by
      rw [← sum_div, ← sum_mul]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (multiples_weight Y hY R C h hh) (sq_nonneg B))
        (Nat.cast_nonneg h)).trans (le_of_eq ?_)
      ring
/-- Triangle inequality over all incoming rows and gcds in (4.11).
Index i represents the full pair (r,h), weights are inside B. -/
theorem diagonal_error {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hn : 0 < n) (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R : ℕ) (h : ι → ℕ) (hd : ∀ i, h i ∣ n) (u : ι → Fin C → V)
    (hz : ∀ i a, ¬h i ∣ a.val → u i a = 0)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i) (hu : ∀ i a, ‖u i a‖ ≤ B i) :
    rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
      ‖∑ i, mult (h i) e.2 • u i e.1‖) ≤ ∑ i, B i / (h i : ℝ) := by
  have hw : ∀ e : Fin C × Fin n, 0 ≤ averageWeight (digitWeight Y R) e :=
    fun e => div_nonneg (digitWeight_bounds Y hY R e.1).1 (by positivity)
  let f (i : ι) (e : Fin C × Fin n) : ℝ := mult (h i) e.2 * ‖u i e.1‖
  refine (rms_mono hw (fun e => norm_nonneg _) (g := fun e => ∑ i, f i e) ?_).trans ?_
  · intro e
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    unfold mult
    split <;> norm_num
  · refine (rms_sum hw univ f).trans (sum_le_sum fun i _ => ?_)
    exact single_diagonal hn Y hY R (h i) (hd i) (fun a => ‖u i a‖)
      (fun a ha => by rw [hz i a ha, norm_zero]) (hB i) (fun a => by simpa using hu i a)
end SmallDiagonal

section Assemble
variable {n C : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {I J : Type*} [Fintype I] [Fintype J]

/-- The diagonal contribution of an arbitrary complex vector with the
weight from (4.10). -/
def diagNorm (Y : ℕ → ℕ) (R : ℕ) (x : Fin C × Fin n → V) :=
  rms (averageWeight (digitWeight Y R)) (fun e => ‖x e‖)

omit [InnerProductSpace ℂ V] in
theorem diag_change (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R : ℕ) (x z : Fin C × Fin n → V) :
    diagNorm Y R (x-z) ≤ diagNorm Y R x + diagNorm Y R z := by
  have hw : ∀ e : Fin C × Fin n, 0 ≤ averageWeight (digitWeight Y R) e :=
    fun e => div_nonneg (digitWeight_bounds Y hY R e.1).1 (by positivity)
  exact (rms_mono hw (fun e => norm_nonneg ((x-z) e)) (g := fun e => ‖x e‖ + ‖z e‖)
    (fun e => norm_sub_le _ _)).trans (rms_add hw _ _)

/-- The sum of signed errors is grouped by the output divisor.
Grouping the errors costs no extra divisor count. -/
def charge (out : I → Div n) (w : I → ℝ) (r : Div n) :=
  ∑ i with out i = r, w i

theorem charge_total (out : I → Div n) (w : I → ℝ) :
    (∑ r, charge out w r) = ∑ i, w i := sum_fiberwise univ out w

theorem charge_dot (out : I → Div n) (w : I → ℝ) (c : Div n → ℝ) :
    ∑ r, |c r| * charge out w r = ∑ i, |c (out i)| * w i := by
  simp only [charge, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

/-- The finite estimate needed to supply each step of ordered_tail.
The inputs are a row-wise bound on unequal digits, a bound on the
equal-digit projection, the missing vectors, and a row sum for the
remaining error. The output is exactly the one-step error inequality. -/
theorem single_step (hn : 0 < n) (Y : ℕ → ℕ) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R : ℕ) (c : Div n → ℝ) (u : V) (x : Fin C × Fin n → V)
    (v : I → Fin C → V) (o : I → Div n) (w : I → ℝ)
    (z : J → Fin C → V) (a : J → Div n) (h : J → ℕ)
    (b : Div n → ℝ) (d : J → ℝ)
    (hd : ∀ j, h j ∣ n) (hd0 : ∀ j, 0 ≤ d j)
    (hz : ∀ j t, ¬h j ∣ t.val → z j t = 0)
    (hz' : ∀ j t, ‖z j t‖ ≤ d j)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i j, cross (v i) (v j) ≤ w i * w j)
    (hp : (∑ t, ‖blend v (fun i => ↑(c (o i))) t‖^2) ≤
      (diagNorm Y R (x - fun e : Fin C × Fin n =>
        ∑ j, mult (h j) e.2 • ((c (a j)) • z j e.1)))^2)
    (hm : ‖u - ∑ t, blend v (fun i => ↑(c (o i))) t‖ ≤ ∑ r, |c r| * b r) :
    ‖u‖ ≤ (∑ r, (b r + charge a (fun j => d j / h j) r + charge o w r) * |c r|) +
      diagNorm Y R x := by
  let t (j : J) (k : Fin C) := c (a j) • z j k
  let y (e : Fin C × Fin n) := ∑ j, mult (h j) e.2 • t j e.1
  have h0 : 0 ≤ diagNorm Y R (x-y) := Real.sqrt_nonneg _
  have hdg : diagNorm Y R y ≤ ∑ r, |c r| * charge a (fun j => d j / h j) r := by
    rw [charge_dot]
    refine (diagonal_error hn Y hY R h hd t ?_
      (fun j => |c (a j)| * d j) (fun j => mul_nonneg (abs_nonneg _) (hd0 j)) ?_).trans ?_
    · intro j k hk
      simp [t, hz j k hk]
    · intro j k
      simp only [t, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hz' j k) (abs_nonneg _)
    · exact le_of_eq (sum_congr rfl fun j _ => mul_div_assoc |c (a j)| (d j) (h j : ℝ))
  have hch := (diag_change Y hY R x y).trans (add_le_add_right hdg _)
  have ht := ordered_recurrence v (fun r => ↑(c r)) o w _ _ u b
    (charge a (fun j => d j / h j)) hc hw h0 hp
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using hm)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hch)
  simp only [Complex.norm_real, Real.norm_eq_abs] at ht
  rw [add_comm]
  refine ht.trans (le_of_eq ?_)
  exact congrArg (diagNorm Y R x + ·) (sum_congr rfl fun r _ => mul_comm _ _)

end Assemble

section FromPieces

/-- Finite estimates before the final norm iteration. The two exceptional
terms use different sets of indices. The first represents pairs of removed
factors and the second represents the discarded part inside the diagonal. -/
structure Bounds (n C : ℕ) (Y : ℕ → ℕ) (keep : ℕ → Div n → Bool)
    (V I J : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] [Fintype J] (L : ℕ) where
  F : ℕ → ℕ → (Div n → ℝ) → V
  initial : Div n → ℝ
  initial_nonneg : ∀ r, 0 ≤ initial r
  first : ∀ R c, ‖F 0 R c‖ ≤ ∑ r, initial r * |c r|
  out : I → Div n
  out' : J → Div n
  h : J → ℕ
  dvd : ∀ j, h j ∣ n
  b : ℕ → Div n → ℝ
  w : ℕ → I → ℝ
  d : ℕ → J → ℝ
  bpos : ∀ k r, 0 ≤ b k r
  wpos : ∀ k i, 0 ≤ w k i
  dpos : ∀ k j, 0 ≤ d k j
  v : ℕ → ℕ → I → Fin C → V
  z : ℕ → ℕ → J → Fin C → V
  vanishes : ∀ k < L, ∀ R j (t : Fin C), ¬h j ∣ t.val → z k R j t = 0
  small : ∀ k < L, ∀ R j t, ‖z k R j t‖ ≤ d k j
  different : ∀ k < L, ∀ R i j, cross (v k R i) (v k R j) ≤ w k i * w k j
  equal : ∀ k < L, ∀ R (c : Div n → ℝ),
    (∑ t, ‖blend (v k R) (fun i => ↑(c (out i))) t‖^2) ≤
      (diagNorm Y R ((fun e : Fin C × Fin n =>
        F k (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r))) -
        fun e : Fin C × Fin n =>
          ∑ j, mult (h j) e.2 • ((c (out' j)) • z k R j e.1)))^2
  missing : ∀ k < L, ∀ R (c : Div n → ℝ),
    ‖F (k+1) R c - ∑ t, blend (v k R) (fun i => ↑(c (out i))) t‖ ≤
      ∑ r, |c r| * b k r

namespace Bounds
variable {n C L : ℕ} {Y : ℕ → ℕ} {keep : ℕ → Div n → Bool}
    {V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] [Fintype J]
    (p : Bounds n C Y keep V I J L)

def error : ℕ → Div n → ℝ
  | 0 => p.initial
  | k+1 => fun r => p.b k r + charge p.out' (fun j => p.d k j / p.h j) r +
                         charge p.out (p.w k) r

theorem nonnegative (k : ℕ) (r : Div n) : 0 ≤ p.error k r := by
  cases k with
  | zero => exact p.initial_nonneg r
  | succ k =>
    exact add_nonneg (add_nonneg (p.bpos k r)
      (sum_nonneg fun j _ => div_nonneg (p.dpos k j) (Nat.cast_nonneg _)))
      (sum_nonneg fun i _ => p.wpos k i)

theorem total (k : ℕ) : (∑ r, p.error (k+1) r) =
    (∑ r, p.b k r) + (∑ j, p.d k j / p.h j) + (∑ i, p.w k i) := by
  simp only [error, sum_add_distrib, charge_total]

theorem step (hn : 0 < n) (hY : ∀ a, 0 < a → Y a ≤ a)
    (k : ℕ) (hk : k < L) (R : ℕ) (c : Div n → ℝ) :
    ‖p.F (k+1) R c‖ ≤
      (∑ r, p.error (k+1) r * |c r|) +
       rms (averageWeight (digitWeight Y R)) (fun e : Fin C × Fin n =>
         ‖p.F k (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r))‖) :=
  single_step hn Y hY R c (p.F (k+1) R c)
    (fun e : Fin C × Fin n =>
      p.F k (Y e.1) (fun r => accepted keep e r * c (newIndex e.1 r)))
    (p.v k R) p.out (p.w k) (p.z k R) p.out' p.h (p.b k) (p.d k)
    p.dvd (p.dpos k) (p.vanishes k hk R) (p.small k hk R)
    (p.wpos k) (p.different k hk R) (p.equal k hk R c) (p.missing k hk R c)

/-- Bound on the final summed norms from the separate pieces.
Indices in F are shifted down by three. Each error bound is uniform
in R. No conclusion about the existence of such bounds is assumed
outside this theorem's explicit hypotheses. -/
theorem decay (hn : 0 < n) (hY : ∀ a, 0 < a → Y a ≤ a)
    (R : ℕ → Div n → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j ≤ L, M (j+3) = ∑ t, ‖p.F j (R j t) (Ending.atom t)‖)
    (H σ E B : ℝ)
    (hH : ∀ r : Div n, √(∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ)) *
      √(2*(1+harmonic C)) ≤ H)
    (hh : 1 ≤ H) (hs : 3/4 ≤ σ) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (he : 256 * H * E ≤ 1)
    (hm : ∀ i ≤ 3, M i ≤ B) (hv0 : ∑ r, p.initial r ≤ B)
    (hV : ∀ i < L, (∑ r, p.b i r) + (∑ j, p.d i j / p.h j) + (∑ j, p.w i j) ≤
        E * (M (i+2) + M (i+1)) + B * σ^(i+1)) :
    M (L+3) ≤ 128 * H * B * σ^(L+3) := by
  refine ordered_decay hn Y hY keep (fun j R c => ‖p.F j R c‖) p.error L
    (fun _ _ _ => norm_nonneg _) p.nonnegative p.first (p.step hn hY) R M hM
    H σ E B hH hh hs hE hB he hm hv0 ?_
  intro i hi
  rw [p.total]
  exact hV i hi

end Bounds
end FromPieces

end
end PierceResidues.Fourier
