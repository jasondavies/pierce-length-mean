module

public import PiercePeriods

/-!
# Combining the two estimates for the initial norm
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical ComplexConjugate

noncomputable section

variable {ι : Type*} {n W R j B : ℕ} {x y : ℤ} {u l : List ℕ}
  {V : ℝ} {S : Finset (List ℕ)} {c : List ℕ → ℂ}

theorem weight_sq (s : Finset ι) (f g h : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hf : ∀ i ∈ s, f i ^ 2 ≤ g i * h i) :
    (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, g i) * ∑ i ∈ s, h i := by
  have le : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, √(g i) * √(h i) := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    rw [← Real.sqrt_mul (hg i hi), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hf i hi)
  refine le_trans (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2) ?_
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(g i)) (fun i => √(h i))
  rwa [sum_congr rfl (fun i hi => Real.sq_sqrt (hg i hi)),
    sum_congr rfl (fun i hi => Real.sq_sqrt (hh i hi))] at h

theorem divisorCost_pos (hu : 0 < u.prod) : 0 < divisorCost u := by
  unfold divisorCost
  refine List.prod_pos fun z hz => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have hp := Nat.pos_of_dvd_of_pos (List.dvd_prod ha) hu
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩)

def classAt (n : ℕ) (u : List ℕ) : Cell :=
  ⟨denominator n u.prod, period n u.prod, constant u⟩

def goodStart (n R : ℕ) (l : List ℕ) (V : ℝ) (c : List ℕ → ℂ) (u : List ℕ) :=
  Valid 1 R u ∧ removals n u = l ∧ divisorCost u ≤ V ∧ ‖c u‖ ≤ 1 / (R * (u.prod:ℝ))

theorem present_bound (hn : 0 < n) (hR : 1 ≤ R) (hs : goodStart n R l V c u)
    (hp : present n u y) :
    ‖c u * (value (n/l.prod) (classAt n u) y : ℂ)‖^2 ≤
      1 / (divisorCost u * charge n (origin n u y) u) *
      (V / ((R:ℝ) * l.prod)^2 * invoice n u y) := by
  obtain ⟨hv, hl, ht, hc⟩ := hs
  have h := hv.prod_pos Nat.one_pos
  have hu := period_positive h n
  have hq := charge_pos n (origin n u y) hv le_rfl
  have hg : l.prod = Nat.gcd n u.prod := by rw [← hl, removals_prod hn]
  have hk : 0 < l.prod := hg.symm ▸ Nat.gcd_pos_of_pos_left _ hn
  have h1 := divisorCost_pos h
  have h2 : (u.prod:ℝ) = l.prod * (period n u.prod:ℝ) := by
    rw [hg]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right n u.prod)).symm
  have hy : value (n/l.prod) (classAt n u) y = period n u.prod := by
    rw [← removal_den hn hl, value]
    exact ite_eq_left hp
  rw [hy, norm_mul, Complex.norm_real, Real.norm_natCast, invoice, ite_eq_left hp]
  calc
    _ ≤ (1 / (R * (u.prod:ℝ)) * (period n u.prod:ℝ))^2 := by gcongr
    _ = 1 / (divisorCost u * charge n (origin n u y) u) *
          (divisorCost u / ((R:ℝ) * l.prod)^2 * charge n (origin n u y) u) := by
      rw [h2]
      field_simp
    _ ≤ _ := by gcongr

theorem density_reverse (hn : 0 < n) (hR : 1 ≤ R) (hV : 0 ≤ V)
    (hs : ∀ u ∈ S, goodStart n R l V c u) (y : ℤ) :
    ‖density (n/l.prod) S (classAt n) c y‖^2 ≤
      (1 + log R)^l.length * (V / ((R:ℝ) * l.prod)^2 * ∑ u ∈ S, invoice n u y) := by
  let T := S.filter fun u => present n u y
  let x (u : List ℕ) := origin n u y
  have sub : T ⊆ S := filter_subset ..
  have had : ∀ u ∈ T, Valid 1 R u ∧ removals n u = l ∧ evolve n (x u) u = y := by
    intro u hu
    exact ⟨(hs u (sub hu)).1, (hs u (sub hu)).2.1, origin_spec hn (mem_filter.mp hu).2⟩
  have e : density (n/l.prod) S (classAt n) c y = density (n/l.prod) T (classAt n) c y := by
    symm
    refine sum_subset sub ?_
    intro u hu ht
    have h : ¬present n u y := fun p => ht (mem_filter.mpr ⟨hu,p⟩)
    unfold present at h
    simp only [← removal_den hn (hs u hu).2.1, value, classAt, h, ↓reduceIte,
      Complex.ofReal_zero, mul_zero]
  rw [e]
  have hn' : ∀ u ∈ S, 0 ≤ invoice n u y := by
    intro u hu
    rw [invoice]
    split
    · exact (charge_pos _ _ (hs _ hu).1 le_rfl).le
    · exact le_rfl
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T
    (fun u => c u * (value (n/l.prod) (classAt n u) y:ℂ))) 2) ?_
  refine le_trans (weight_sq T _ (fun u => 1 / (divisorCost u * charge n (x u) u))
    (fun u => V / ((R:ℝ) * l.prod)^2 * invoice n u y) ?_
    (fun u hu => mul_nonneg (by positivity) (hn' u (sub hu)))
    (fun u hu => present_bound hn hR (hs u (sub hu)) (mem_filter.mp hu).2)) ?_
  rotate_left
  · rw [← mul_sum]
    refine mul_le_mul (rank_sum (w := id) hn hR (Set.injOn_id _) had)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun u hu _ => hn' u hu)) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun u hu => hn' u (sub hu))) ?_
    have := log_natCast_nonneg R
    positivity
  · intro u hu
    exact div_nonneg zero_le_one (mul_nonneg
      (divisorCost_pos ((had u hu).1.prod_pos Nat.one_pos)).le
      (charge_pos _ _ (had u hu).1 le_rfl).le)


theorem fixed_removals (hn : 0 < n) (hR : 1 ≤ R) (hV : 0 ≤ V)
    (hw : 0 < W) (hp : 0 < l.prod) (hs : ∀ u ∈ S, goodStart n R l V c u)
    (hb : ∀ u ∈ S, period n u.prod ≤ B ∧ period n u.prod ∣ W) :
    ‖synthesis B S (classAt n) c‖^2 ≤ 1 / (l.prod:ℝ) *
      ((1 + log R)^l.length * V / (W * (R:ℝ)^2) *
        ∑ u ∈ S, (∑ y ∈ cycle W, invoice n u y) / Nat.gcd n u.prod) := by
  have h := sum_le_sum (s := cycle W) (fun y _ => density_reverse hn hR hV hs y)
  have hg : ∀ u ∈ S, Nat.gcd n u.prod = l.prod := by
    intro u hu
    rw [← removals_prod hn, (hs u hu).2.1]
  rw [cycle_norm _ _ _ _ (B := B) ?_, ← mul_sum, ← mul_sum, sum_comm] at h
  · simp_rw [sum_congr rfl (fun u hu => congrArg (fun k : ℕ =>
        (∑ y ∈ cycle W, invoice n u y) / (k:ℝ)) (hg u hu))]
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < W by positivity)]
    refine le_trans h (le_of_eq ?_)
    simp only [div_eq_mul_inv, ← sum_mul]
    field_simp
  · intro u hu
    have hc : Nat.Coprime (n / l.prod) (period n u.prod) := by
      rw [← removal_den hn (hs u hu).2.1]
      exact den_period hn _
    exact ⟨period_positive ((hs u hu).1.prod_pos Nat.one_pos) n, (hb u hu).1, hc, (hb u hu).2⟩

def prefixCost (B n R j : ℕ) (S : Finset (List ℕ)) (c : List ℕ → ℂ) :=
  ∑ l ∈ pieces R j, ‖synthesis B (S.filter fun u => removals n u = l) (classAt n) c‖

theorem prefix_sq (hn : 0 < n) (hR : 1 ≤ R) (hV : 0 ≤ V)
    (hw : 0 < W) (hW : ∀ l ∈ pieces R j, l.prod ∣ W)
    (hm : ∀ u ∈ S, ∀ d ∈ Icc 1 R, d * period n u.prod ∣ W)
    (hs : ∀ u ∈ S, Valid 1 R u ∧ u.length = j ∧ divisorCost u ≤ V ∧
      ‖c u‖ ≤ 1 / (R * (u.prod:ℝ))) (hb : ∀ u ∈ S, period n u.prod ≤ B) :
    prefixCost B n R j S c ^ 2 ≤ V * (2 * (1 + log R)^5)^j / R := by
  have hr := log_natCast_nonneg R
  have mt : ∀ u ∈ S, removals n u ∈ pieces R j := by
    intro u hu
    rw [← (hs u hu).2.1]
    exact removals_mem le_rfl (hs u hu).1 n
  let cost (u : List ℕ) := (∑ y ∈ cycle W, invoice n u y) / Nat.gcd n u.prod
  have cp : ∀ u ∈ S, 0 ≤ cost u := by
    intro u hu
    refine div_nonneg (sum_nonneg fun y _ => ?_) (by positivity)
    rw [invoice]
    split
    · exact (charge_pos _ _ (hs u hu).1 le_rfl).le
    · exact le_rfl
  let C := (1 + log R)^j * V / (W * (R:ℝ)^2)
  have cp' : 0 ≤ C := by unfold C; positivity
  unfold prefixCost
  refine le_trans (weight_sq (pieces R j) _ (fun l => 1 / (l.prod:ℝ))
    (fun l => C * ∑ u ∈ S with removals n u = l, cost u)
    (fun _ _ => by positivity) (fun _ _ => mul_nonneg cp'
      (sum_nonneg fun u hu => cp u (mem_filter.mp hu).1)) ?_) ?_
  · intro l hl
    have e := ((mem_pieces ..).mp hl).1
    unfold C
    rw [← e]
    refine fixed_removals hn hR hV hw (pieces_pos hl) ?_ ?_
    · intro u hu
      obtain ⟨hu,eq⟩ := mem_filter.mp hu
      exact ⟨(hs u hu).1, eq, (hs u hu).2.2⟩
    · intro u hu
      have h := (mem_filter.mp hu).1
      exact ⟨hb _ h, by simpa using hm _ h 1 (mem_Icc.mpr ⟨le_rfl,hR⟩)⟩
  · rw [← mul_sum, sum_fiberwise_of_maps_to mt]
    have hf := invoice_total hR hn hw hW hm (fun u hu => ⟨(hs u hu).1,(hs u hu).2.1⟩)
    refine le_trans (mul_le_mul (pieces_harmonic hR j) (mul_le_mul_of_nonneg_left hf cp')
      (mul_nonneg cp' (sum_nonneg cp)) (by positivity)) (le_of_eq ?_)
    unfold C
    simp only [mul_pow, ← pow_mul]
    field_simp
    ring


/-- No choice of a period is required from a caller. -/
theorem prefix_bound (hn : 0 < n) (hR : 1 ≤ R) (hV : 0 ≤ V)
    (hs : ∀ u ∈ S, Valid 1 R u ∧ u.length = j ∧ divisorCost u ≤ V ∧
      ‖c u‖ ≤ 1 / (R * (u.prod:ℝ))) (hb : ∀ u ∈ S, period n u.prod ≤ B) :
    prefixCost B n R j S c ≤ √V * (2 * (1 + log R)^3)^j := by
  let W := (∏ l ∈ pieces R j, l.prod) * (∏ u ∈ S, ∏ d ∈ Icc 1 R, d * period n u.prod)
  have hw : 0 < W := Nat.mul_pos (prod_pos (fun _ h => pieces_pos h))
    (prod_pos fun u hu => prod_pos fun d hd => Nat.mul_pos (mem_Icc.mp hd).1
      (period_positive ((hs _ hu).1.prod_pos Nat.one_pos) n))
  have hW : ∀ l ∈ pieces R j, l.prod ∣ W := fun _ h => dvd_mul_of_dvd_left (dvd_prod_of_mem _ h) _
  have hm : ∀ u ∈ S, ∀ d ∈ Icc 1 R, d * period n u.prod ∣ W := fun u hu _ hd =>
    dvd_mul_of_dvd_right ((dvd_prod_of_mem (fun d => d * period n u.prod) hd).trans
      (dvd_prod_of_mem (fun w : List ℕ => ∏ d ∈ Icc 1 R, d * period n w.prod) hu)) _
  have h := prefix_sq hn hR hV hw hW hm hs hb
  have hr := log_natCast_nonneg R
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hV, ← pow_mul, mul_comm j, pow_mul]
  refine le_trans (h.trans (div_le_self (by positivity) (by exact_mod_cast hR)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hV)
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul (by norm_num)
    (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity) (by norm_num)

end

end Paper
end PierceResidues
