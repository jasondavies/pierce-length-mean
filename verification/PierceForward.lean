module

public import PierceTokens

/-!
# Weighted elimination of the first remaining digit
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n R A a g d j : ℕ} {x : ℤ} {u l : List ℕ} {S : Finset (List ℕ)}

def candidates (R : ℕ) (x : ℤ) (p : Option ℤ) (g : ℕ) : Finset ℕ :=
  (Icc 1 R).filter fun d => (d:ℤ) ∣ x ∧ recover p d = g

/-- The divisor d is already fixed when estimating the sum over the word u. -/
def trunk (n : ℕ) (x : ℤ) (d : ℕ) : List ℕ → List ℕ → ℝ
  | [], _ => 0
  | a :: u, l => if d ∈ choices n a x then
      resolved (denominator n a) (update n a x) (some x) u l / u.prod / a else 0

theorem trunk_nonneg (n : ℕ) (x : ℤ) (d : ℕ) (u l : List ℕ) :
    0 ≤ trunk n x d u l := by
  cases u with
  | nil => simp [trunk]
  | cons =>
    rw [trunk]
    split
    · exact div_nonneg (div_nonneg (resolved_nonneg ..) (by positivity)) (by positivity)
    · exact le_rfl

theorem resolved_trunk (n : ℕ) (x : ℤ) (p : Option ℤ) (g : ℕ) (l : List ℕ) (hu : Valid A R u) :
    resolved n x p u (g::l) / u.prod =
      ∑ d ∈ candidates R x p g, trunk n x d u l := by
  cases u with
  | nil => simp [trunk, resolved]
  | cons a u =>
    have ha := (mem_Ico.mp (valid_mem hu (List.mem_cons_self ..))).2
    have eq : (candidates R x p g).filter (· ∈ choices n a x) = tokens n a x p g := by
      ext d
      simp only [candidates, tokens, choices, mem_filter, mem_Icc]
      grind
    simp only [resolved, List.prod_cons, Nat.cast_mul, trunk, ← sum_filter, eq,
      sum_const, nsmul_eq_mul]
    ring

def heads (S : Finset (List ℕ)) (a : ℕ) :=
  (S.filter (fun u => u.headD 0 = a)).image List.tail

theorem mem_heads (ha : 0 < a) : u ∈ heads S a ↔ a :: u ∈ S := by
  constructor
  · intro h
    obtain ⟨v, hv', rfl⟩ := mem_image.mp h
    obtain ⟨hv, hh⟩ := mem_filter.mp hv'
    cases v with
    | nil => exact (ha.ne hh).elim
    | cons => simp only [List.headD_cons] at hh; subst a; exact hv
  · exact fun h => mem_image.mpr ⟨a::u, mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem trunk_split (hA : 1 ≤ A) (hs : ∀ u ∈ S, Valid A R u)
    (n : ℕ) (x : ℤ) (d : ℕ) (l : List ℕ) :
    ∑ u ∈ S, trunk n x d u l ≤
      ∑ a ∈ Icc (max A d) R, (∑ u ∈ heads S a,
        resolved (denominator n a) (update n a x) (some x) u l / u.prod) / a := by
  let T := S.filter fun u => trunk n x d u l ≠ 0
  have pos : ∀ u ∈ T, u.headD 0 ∈ Icc (max A d) R := by
    intro u hu
    obtain ⟨hm,h⟩ := mem_filter.mp hu
    cases u with
    | nil => simp [trunk] at h
    | cons a u =>
      obtain ⟨h1,h2⟩ := mem_Ico.mp (valid_mem (hs _ hm) (List.mem_cons_self ..))
      rw [trunk] at h
      split at h
      · next hd => exact mem_Icc.mpr ⟨max_le h1 (mem_Icc.mp (mem_filter.mp hd).1).2, h2.le⟩
      · contradiction
  rw [← sum_filter_of_ne (p := fun u => trunk n x d u l ≠ 0) (fun _ _ h => h),
    ← sum_fiberwise_of_maps_to pos]
  refine sum_le_sum fun a ha => ?_
  have hp : 0 < a := hA.trans ((le_max_left _ _).trans (mem_Icc.mp ha).1)
  rw [div_eq_mul_inv, sum_mul]
  refine sum_injected List.tail ?_ ?_ ?_ (fun _ _ =>
    mul_nonneg (div_nonneg (resolved_nonneg ..) (by positivity)) (by positivity))
  · exact fun v hv => mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,
      (mem_filter.mp hv).2⟩, rfl⟩
  · intro v hv w hw h
    have ev := (mem_filter.mp hv).2
    have ew := (mem_filter.mp hw).2
    cases v <;> cases w <;> simp_all only [List.headD_nil, List.headD_cons,
      List.tail_nil, List.tail_cons] <;> grind
  · intro v hv
    have ev := (mem_filter.mp hv).2
    cases v with
    | nil => exact (hp.ne ev).elim
    | cons a' v =>
      simp only [List.headD_cons] at ev
      subst a'
      rw [trunk, List.tail_cons, div_eq_mul_inv (_ / _) (a:ℝ)]
      split
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (resolved_nonneg ..) (by positivity)) (by positivity)


theorem eliminate (hR : 1 ≤ R) (hA : 1 ≤ A) (n g : ℕ) (x : ℤ) :
    ∑ a ∈ Icc A R, ∑ d ∈ candidates R (update n a x) (some x) g,
       1 / (a:ℝ) / (max a d : ℕ) ≤ 2 * (1 + log R)^2 / A := by
  let y := x / (g:ℤ)
  let m := (n:ℤ) / g
  refine le_trans ?_ (progression_total hR hA y m)
  rw [sum_sigma', sum_sigma']
  have prop : ∀ b ∈ (Icc A R).sigma (fun a => candidates R (update n a x) (some x) g),
      g ∣ b.2 ∧ 0 < g ∧ (⟨b.2 / g, b.1⟩ : Σ _ : ℕ, ℕ) ∈
        (Icc 1 R).sigma (fun e => stepDigits R A e y m) := by
    intro b hb
    obtain ⟨ha, hd⟩ := mem_sigma.mp hb
    obtain ⟨hr, ht, hg⟩ := mem_filter.mp hd
    obtain ⟨hp, hq⟩ := mem_Icc.mp hr
    change Nat.gcd b.2 x.natAbs = g at hg
    subst g
    have hh := Nat.gcd_pos_of_pos_left x.natAbs hp
    exact ⟨Nat.gcd_dvd_left .., hh, mem_sigma.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.gcd_le_left _ hp) hh, (Nat.div_le_self ..).trans hq⟩,
      mem_filter.mpr ⟨ha, (initial_progression hp ht).2.2⟩⟩⟩
  refine sum_injected (fun b => ⟨b.2 / g, b.1⟩) (fun b hb => (prop b hb).2.2)
    ?_ ?_ (fun _ _ => by positivity)
  · intro b hb c hc h
    have h1 := congrArg (fun r : Σ _ : ℕ, ℕ => r.1) h
    have h2 := congrArg (fun r : Σ _ : ℕ, ℕ => r.2) h
    have h3 : b.2 = c.2 :=
      (Nat.mul_div_cancel' (prop b hb).1).symm.trans
        ((congrArg (g * ·) h1).trans (Nat.mul_div_cancel' (prop c hc).1))
    exact Sigma.ext h2 (heq_of_eq h3)
  · intro b hb
    have hp : 0 < b.1 := hA.trans (mem_Icc.mp (mem_sigma.mp hb).1).1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast max_le_max (le_refl b.1) (Nat.div_le_self b.2 g))

theorem trunk_cost (hR : 1 ≤ R) (hA : 1 ≤ A) (n : ℕ) (x : ℤ) (d : ℕ)
    (hs : ∀ u ∈ S, Valid A R u ∧ u.length = l.length + 1) :
    ∑ u ∈ S, trunk n x d u l ≤
      R * (2 * (1 + log R)^2)^l.length / (max A d : ℕ) := by
  induction l generalizing A n x d S with
  | nil =>
    refine le_trans (trunk_split hA (fun u hu => (hs u hu).1) n x d []) ?_
    have hc : ∑ _a ∈ Icc (max A d) R, (1 : ℝ) / max (A : ℝ) d ≤ (R:ℝ) / max (A:ℝ) d := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega :
        #(Icc (max A d) R) ≤ R)) (by positivity)
    simp only [Nat.cast_max, List.length_nil, pow_zero, mul_one]
    refine le_trans (sum_le_sum ?_) hc
    intro a ha
    have hp := (mem_Icc.mp ha).1
    have ap : 0 < a := hA.trans ((le_max_left _ _).trans hp)
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by exact_mod_cast hp)
    have sub : heads S a ⊆ {[]} := by
      intro v hv
      have hl := (hs _ ((mem_heads ap).mp hv)).2
      simpa using hl
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ =>
      div_nonneg (resolved_nonneg ..) (Nat.cast_nonneg v.prod))) ?_
    simp [resolved]
  | cons g l ih =>
    refine le_trans (trunk_split hA (fun u hu => (hs u hu).1) n x d (g::l)) ?_
    let C : ℝ := R * (2 * (1 + log R)^2)^l.length
    have cp : 0 ≤ C := by unfold C; positivity
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (eliminate hR
      (hA.trans (le_max_left A d)) n g x) cp).trans (le_of_eq ?_))
    · rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have ap : 0 < a := hA.trans ((le_max_left _ _).trans (mem_Icc.mp ha).1)
      have hh : ∀ v ∈ heads S a, Valid (a+1) R v ∧ v.length = l.length + 1 := by
        intro v hv
        obtain ⟨h1,h2⟩ := hs _ ((mem_heads ap).mp hv)
        exact ⟨h1.2, Nat.succ.inj h2⟩
      rw [sum_congr rfl (fun v hv => resolved_trunk _ _ _ _ _ (hh v hv).1), sum_comm, mul_sum,
        div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun b _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega) _ _ b hh) (by positivity)) ?_
      calc
        _ ≤ C / (max a b : ℕ) * (a:ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left cp (by positivity) ?_)
            (by positivity)
          exact_mod_cast max_le_max (Nat.le_succ a) (le_refl b)
        _ = _ := by ring
    · rw [List.length_cons, pow_succ]
      unfold C
      ring


theorem charged_sum (hR : 1 ≤ R) (hn : 0 < n) (x : ℤ) (l : List ℕ)
    (hs : ∀ u ∈ S, Valid 1 R u ∧ u.length = l.length) :
    ∑ u ∈ S, resolved n x none u l / u.prod ≤
      if (l.prod:ℤ) ∣ x then R * (2 * (1 + log R)^2)^l.length else (0:ℝ) := by
  split
  · cases l with
    | nil =>
      have sub : S ⊆ {[]} := by
        intro v hv
        simpa using (hs v hv).2
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ =>
        div_nonneg (resolved_nonneg ..) (Nat.cast_nonneg v.prod))) ?_
      simpa [resolved] using (show (1:ℝ) ≤ R by exact_mod_cast hR)
    | cons g l =>
      have hl := log_natCast_nonneg R
      have sub : candidates R x none g ⊆ {g} :=
        fun _ h => mem_singleton.mpr (mem_filter.mp h).2.2
      rw [sum_congr rfl fun v hv => resolved_trunk _ _ _ _ _ (hs v hv).1, sum_comm]
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
        sum_nonneg fun _ _ => trunk_nonneg ..)) ?_
      rw [sum_singleton, List.length_cons, pow_succ, ← mul_assoc]
      refine (trunk_cost hR le_rfl n x g hs).trans ?_
      refine le_trans (div_le_self (by positivity) (by exact_mod_cast le_max_left 1 g)) ?_
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  · next h =>
    refine le_of_eq (sum_eq_zero fun v _ => ?_)
    rw [not_ne_iff.mp (mt (resolved_dvd (u := v) hn) h), zero_div]

def major (R j : ℕ) (x : ℤ) : ℝ :=
  (R * (2 * (1 + log R)^2)^j) * ∑ l ∈ pieces R j, if (l.prod:ℤ) ∣ x then (1:ℝ) else 0

theorem forward_major (hR : 1 ≤ R) (hn : 0 < n) (x : ℤ)
    (hs : ∀ u ∈ S, Valid 1 R u ∧ u.length = j) :
    ∑ u ∈ S, charge n x u / u.prod ≤ major R j x := by
  have eq : ∀ u ∈ S, charge n x u = ∑ l ∈ pieces R j, resolved n x none u l := by
    intro u hu
    rw [charge_resolve n x none (hs u hu).1, (hs u hu).2]
  simp_rw [sum_congr rfl (fun u hu => congrArg (fun t : ℝ => t / u.prod) (eq u hu))]
  simp only [div_eq_mul_inv, sum_mul]
  rw [sum_comm, major, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have h := ((mem_pieces ..).mp hl).1
  simpa only [h, div_eq_mul_inv, mul_ite, mul_one, mul_zero] using
    (charged_sum hR hn x l (fun u hu => ⟨(hs u hu).1, (hs u hu).2.trans h.symm⟩))

end

end Paper
end PierceResidues
