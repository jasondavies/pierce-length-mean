module

public import PierceCoordinates
public import PierceForward
public import PierceBackward

/-!
# Exact averaging of the initial classes on a finite period
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical ComplexConjugate

noncomputable section

variable {ι : Type*} {n W M R j d B A : ℕ} {x y : ℤ} {u : List ℕ}

def cycle (W : ℕ) := Ioc (0:ℤ) (W:ℤ)

theorem cycle_class (hd : 0 < d) (hw : d ∣ W) (y : ℤ) :
    (#{x ∈ cycle W | x ≡ y [ZMOD (d:ℤ)]} : ℝ) = (W:ℝ) / d := by
  have hp : (0:ℤ) < d := by omega
  have h := Int.Ioc_filter_modEq_card 0 W hp y
  rw [Int.cast_natCast d, Int.floor_div_natCast, Int.floor_div_natCast,
    ← Int.cast_sub, Int.floor_intCast, ← Int.cast_sub, Int.floor_intCast] at h
  obtain ⟨m,rfl⟩ := hw
  rw [Int.natCast_mul, show (d:ℤ)*m-y = 0-y+d*m by ring, Int.add_mul_ediv_left _ _ hp.ne',
    add_sub_cancel_left, max_eq_left (by omega)] at h
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast h

theorem cycle_test (hd : 0 < d) (hw : d ∣ W) (y : ℤ) :
    ∑ x ∈ cycle W, (if x ≡ y [ZMOD (d:ℤ)] then (1:ℝ) else 0) = (W:ℝ) / d := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, cycle_class hd hw]

theorem cycle_complete (hm : 0 < M) (x : ℤ) :
    ∃ z ∈ cycle M, x ≡ z [ZMOD (M:ℤ)] := by
  have h : (0:ℤ) < M := by omega
  have hp := Int.emod_nonneg (x-1) h.ne'
  have hq := Int.emod_lt_of_pos (x-1) h
  refine ⟨(x-1)%M+1, mem_Ioc.mpr ⟨by omega,by omega⟩, ?_⟩
  have e : x-1 ≡ (x-1) % M [ZMOD (M:ℤ)] := by
    unfold Int.ModEq
    rw [Int.emod_emod]
  simpa using e.add_right 1

theorem cycle_overlap (n : ℕ) (a b : Cell) (ha : 0 < a.modulus) (hb : 0 < b.modulus)
    (ca : Nat.Coprime n a.modulus) (wa : a.modulus ∣ W) (wb : b.modulus ∣ W) :
    ∑ x ∈ cycle W, value n a x * value n b x = (W:ℝ) * overlap a b := by
  by_cases h : Nat.gcd a.modulus b.modulus ∣ (a.phase - b.phase).natAbs
  · obtain ⟨z, hz⟩ := two_classes _ _ _ _ ((crt_test a b ca).mpr h)
    have hm := Nat.lcm_pos ha hb
    have h1 : (Nat.gcd a.modulus b.modulus:ℝ) * Nat.lcm a.modulus b.modulus =
        (a.modulus:ℝ) * b.modulus := by exact_mod_cast Nat.gcd_mul_lcm ..
    have eq (x : ℤ) : value n a x * value n b x =
        (if x ≡ z [ZMOD (Nat.lcm a.modulus b.modulus : ℤ)] then (1:ℝ) else 0) *
          ((a.modulus:ℝ) * b.modulus) := by
      simp only [value, ← hz x]
      split_ifs <;> simp <;> tauto
    simp_rw [eq]
    rw [← sum_mul, cycle_test hm (Nat.lcm_dvd wa wb), ← h1, overlap, ite_eq_left h]
    field_simp
  · rw [overlap, ite_eq_right h, Nat.cast_zero, mul_zero]
    refine sum_eq_zero fun x _ => ?_
    unfold value
    split
    · next hx =>
      split
      · next hy =>
        exact (h ((crt_test a b ca).mp
          ((hx.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))).symm.trans
            (hy.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)))))).elim
      · rw [mul_zero]
    · rw [zero_mul]

theorem cycle_norm (n : ℕ) (S : Finset ι) (f : ι → Cell) (c : ι → ℂ)
    (h : ∀ i ∈ S, 0 < (f i).modulus ∧ (f i).modulus ≤ B ∧ Nat.Coprime n (f i).modulus ∧
      (f i).modulus ∣ W) :
    ∑ x ∈ cycle W, ‖density n S f c x‖^2 = W * ‖synthesis B S f c‖^2 := by
  simp_rw [density_sq]
  have he : ∑ x ∈ cycle W, ∑ i ∈ S, ∑ k ∈ S, (conj (c i) * c k).re *
        (value n (f i) x * value n (f k) x) = W * gram S f c := by
    rw [sum_comm, gram, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, cycle_overlap _ _ _ (h i hi).1 (h k hk).1 (h i hi).2.2.1
      (h i hi).2.2.2 (h k hk).2.2.2, mul_left_comm]
  rw [he, synthesis_norm S f c (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩), residueNorm]
  by_cases hw : W = 0
  · simp [hw]
  · rw [Real.sq_sqrt]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < W by positivity)
    rw [← he]
    simp_rw [← density_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _


theorem charge_mod (h : x ≡ y [ZMOD (M:ℤ)]) (hm : ∀ d ∈ Icc 1 R, d ∣ M)
    (hu : Valid A R u) (n : ℕ) : charge n x u = charge n y u := by
  induction u generalizing x y A n with
  | nil => rfl
  | cons a u ih =>
    have hR := (mem_Ico.mp (valid_mem hu (List.mem_cons_self ..))).2
    have e : choices n a x = choices n a y := by
      refine filter_congr fun d hd => ?_
      have hp := mem_Icc.mp hd
      have hd' := hm d (mem_Icc.mpr ⟨hp.1, hp.2.trans hR.le⟩)
      exact and_congr_left' (h.of_dvd (Int.natCast_dvd_natCast.mpr hd')).dvd_iff
    rw [charge, charge, e, update, update, ih ((h.mul_left _).sub_left _) hu.2]

def origin (n : ℕ) (u : List ℕ) (y : ℤ) : ℤ :=
  if h : ∃ x, evolve n x u = y then h.choose else 0

def present (n : ℕ) (u : List ℕ) (y : ℤ) :=
  y ≡ (denominator n u.prod:ℤ)*constant u [ZMOD (period n u.prod:ℤ)]

def invoice (n : ℕ) (u : List ℕ) (y : ℤ) :=
  if present n u y then charge n (origin n u y) u else 0

theorem origin_spec (hn : 0 < n) (h : present n u y) :
    evolve n (origin n u y) u = y := by
  have h' := (evolve_mod hn u).mpr h
  rw [origin, dite_eq_left h']
  exact h'.choose_spec

theorem invoice_sum (hn : 0 < n) (hw : 0 < W) (hu : Valid 1 R u)
    (hm : ∀ d ∈ Icc 1 R, d * period n u.prod ∣ W) (hR : 1 ≤ R) :
    (period n u.prod:ℝ) * ∑ y ∈ cycle W, invoice n u y ≤
      ∑ x ∈ cycle W, charge n x u := by
  let B := period n u.prod
  have hb := period_positive (hu.prod_pos Nat.one_pos) n
  have hd : B ∣ W := by simpa using hm 1 (mem_Icc.mpr ⟨le_rfl,hR⟩)
  obtain ⟨M,e⟩ := hd
  have hp : 0 < M := Nat.pos_of_mul_pos_left (show 0 < B * M by rw [← e]; exact hw)
  have hM : ∀ d ∈ Icc 1 R, d ∣ M := by
    intro d h
    have hh := hm d h
    rw [e, mul_comm d, Nat.mul_dvd_mul_iff_left hb] at hh
    exact hh
  let S := (cycle W).filter (present n u)
  let f := fun y : ℤ => (cycle W).filter (fun x => x ≡ origin n u y [ZMOD (M:ℤ)])
  have eq : ∑ y ∈ S, ∑ x ∈ f y, charge n x u =
      (B:ℝ) * ∑ y ∈ cycle W, invoice n u y := by
    simp only [invoice, ← sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun x hx => charge_mod (mem_filter.mp hx).2 hM hu n,
      sum_const, nsmul_eq_mul, cycle_class hp (show M ∣ W by rw [e]; exact dvd_mul_left ..)]
    rw [show (W:ℝ) = B * (M:ℝ) by exact_mod_cast e, mul_div_cancel_right₀ _ (by positivity)]
  have image : ∀ y ∈ S, ∀ x ∈ f y, evolve n x u ≡ y [ZMOD (W:ℤ)] := by
    intro y hy x hx
    have h := origin_spec hn (mem_filter.mp hy).2
    have c := (mem_filter.mp hx).2
    have hc : (B:ℤ)*x ≡ (B:ℤ)*origin n u y [ZMOD (W:ℤ)] := by
      rw [Int.modEq_iff_dvd, ← mul_sub, e, Int.natCast_mul]
      exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp c)
    replace hc := (hc.mul_left ((-1:ℤ)^u.length)).add_left
      ((denominator n u.prod:ℤ)*constant u)
    simp only [← mul_assoc, show B = period n u.prod by rfl, ← evolve_formula hn, h] at hc
    exact hc
  rw [← eq, sum_sigma']
  refine sum_injected (fun p => p.2) (fun _ h => (mem_filter.mp (mem_sigma.mp h).2).1)
    ?_ (fun _ _ => le_rfl) (fun x _ => (charge_pos n x hu le_rfl).le)
  intro p h q k he
  obtain ⟨hy,hx⟩ := mem_sigma.mp h
  obtain ⟨hz,ht⟩ := mem_sigma.mp k
  have hp := image p.1 hy _ hx
  have hq := image q.1 hz _ ht
  change p.2 = q.2 at he
  rw [he] at hp
  have ht := hp.symm.trans hq
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hy).1
  obtain ⟨h3,h4⟩ := mem_Ioc.mp (mem_filter.mp hz).1
  have c := ht.sub_right 1
  unfold Int.ModEq at c
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at c
  exact Sigma.ext (by omega) (heq_of_eq he)


theorem major_sum (hR : 1 ≤ R) (j : ℕ)
    (hw : ∀ l ∈ pieces R j, l.prod ∣ W) :
    ∑ x ∈ cycle W, major R j x ≤ (W:ℝ) * R * (2 * (1 + log R)^3)^j := by
  rw [show (2 * (1 + log R)^3:ℝ) = (2 * (1 + log R)^2)*(1 + log R) by ring,
    mul_pow, show (W:ℝ) * R * ((2 * (1 + log R)^2)^j * (1 + log R)^j) =
    R * (2 * (1 + log R)^2)^j * (W * (1 + log (R:ℝ))^j) by ring]
  unfold major
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pieces_harmonic hR j) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  simpa only [Int.modEq_zero_iff_dvd, mul_one_div] using
    (cycle_test (pieces_pos hl) (hw l hl) 0).le

theorem invoice_total (hR : 1 ≤ R) (hn : 0 < n) (hw : 0 < W)
    (hW : ∀ l ∈ pieces R j, l.prod ∣ W) {S : Finset (List ℕ)}
    (hm : ∀ u ∈ S, ∀ d ∈ Icc 1 R, d * period n u.prod ∣ W)
    (hs : ∀ u ∈ S, Valid 1 R u ∧ u.length = j) :
    ∑ u ∈ S, (∑ y ∈ cycle W, invoice n u y) / Nat.gcd n u.prod ≤
      (W:ℝ) * R * (2 * (1 + log R)^3)^j := by
  refine le_trans ?_ (major_sum hR j hW)
  refine le_trans ?_ (sum_le_sum fun x _ => forward_major hR hn x hs)
  rw [sum_comm]
  refine sum_le_sum fun u hu => ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  simp only [← div_eq_mul_inv]
  have hp : 0 < u.prod := (hs u hu).1.prod_pos Nat.one_pos
  have hg := Nat.gcd_pos_of_pos_left u.prod hn
  have ht := period_positive hp n
  have hev : (u.prod:ℝ) = (Nat.gcd n u.prod : ℝ) * period n u.prod := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right n u.prod)).symm
  rw [hev, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Nat.gcd n u.prod:ℝ),
    ← mul_assoc, mul_comm _ (period n u.prod:ℝ)]
  exact mul_le_mul_of_nonneg_right (invoice_sum hn hw (hs u hu).1 (hm u hu) hR) (by positivity)

end

end Paper
end PierceResidues
