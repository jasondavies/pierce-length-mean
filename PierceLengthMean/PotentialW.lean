module

public import PierceLengthMean.Strings

/-!
# Weighted sums over digit strings: the moment bounds

`wt X j P p` is the measure of the real numbers whose Pierce digits continue the state
`(last digit j, product P)` by the string `p` and then cross the level `X` at the next digit,
normalized by the measure of the state. `sum_wt_le` is the moment bound of Lemma 8, proved
by a potential-function induction. The analogues for digits capped at `r` are in
`PotentialR`.
-/

@[expose] public section

namespace PierceLengthMean

/-- First-crossing weight of the string `p` from state `(j, P)`. -/
noncomputable def wt (X : ℝ) (j P : ℕ) (p : List ℕ) : ℝ :=
  ((j : ℝ) + 1) /
    ((p.prod : ℝ) * (((max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j) : ℕ) : ℝ) + 1))

/-- The constant of the moment bound: `B λ 0 d = (d+1) ∏_{i=1}^{d} (1 - iλ)⁻¹`. -/
noncomputable def B (lam : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => ((k : ℝ) + 2) / ((k : ℝ) + 1) / (1 - lam * ((n : ℝ) + 1)) * B lam (k + 1) n

lemma rpow_tel (x s : ℝ) (hx : 1 ≤ x) (hs1 : s < 1) :
    (1 - s) * (x + 1) ^ (s - 2) + (x + 1) ^ (s - 1) ≤ x ^ (s - 1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x + 1 := by linarith
  have h2 : (x + 1) ^ (s - 2) = (x + 1) ^ (s - 1) / (x + 1) := by
    rw [show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one hy0.ne']
  have h3 : x ^ (s - 1) = (x + 1) ^ (s - 1) * (x / (x + 1)) ^ (s - 1) := by
    rw [← Real.mul_rpow hy0.le (by positivity)]; congr 1; field_simp
  have hlog : Real.log (x / (x + 1)) ≤ -(1 / (x + 1)) := by
    have := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
    have e : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
    linarith
  have h4 : 1 + (1 - s) / (x + 1) ≤ (x / (x + 1)) ^ (s - 1) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have := Real.add_one_le_exp (Real.log (x / (x + 1)) * (s - 1))
    have : (1 - s) / (x + 1) ≤ Real.log (x / (x + 1)) * (s - 1) := by
      have : (1 - s) / (x + 1) = (s - 1) * (-(1 / (x + 1))) := by ring
      rw [this, mul_comm (Real.log _)]
      exact mul_le_mul_of_nonpos_left hlog (by linarith)
    linarith
  rw [h2, h3]
  have hp : 0 ≤ (x + 1) ^ (s - 1) := by positivity
  have := mul_le_mul_of_nonneg_left h4 hp
  calc (1 - s) * ((x + 1) ^ (s - 1) / (x + 1)) + (x + 1) ^ (s - 1)
      = (x + 1) ^ (s - 1) * (1 + (1 - s) / (x + 1)) := by ring
    _ ≤ _ := this

lemma tel_sum (s : ℝ) (j : ℕ) (hs1 : s < 1) :
    ∀ T : ℕ, j ≤ T →
      ∑ m ∈ Finset.Ioc j T, ((m : ℝ) + 1) ^ (s - 2) + ((T : ℝ) + 1) ^ (s - 1) / (1 - s)
        ≤ ((j : ℝ) + 1) ^ (s - 1) / (1 - s) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hjT ih =>
    rw [Finset.sum_Ioc_succ_top hjT]
    have h := rpow_tel ((T : ℝ) + 1) s (by linarith [(T.cast_nonneg : (0:ℝ) ≤ T)]) hs1
    have h1s : 0 < 1 - s := by linarith
    push_cast
    have : ((T : ℝ) + 1 + 1) ^ (s - 2) + ((T : ℝ) + 1 + 1) ^ (s - 1) / (1 - s)
        ≤ ((T : ℝ) + 1) ^ (s - 1) / (1 - s) := by
      rw [le_div_iff₀ h1s]; rw [add_mul, div_mul_cancel₀ _ h1s.ne']; linarith
    linarith

lemma wt_key_ineq (j T : ℕ) (hjT : j < T) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑ m ∈ Finset.Ioc j T, ((j : ℝ) + 1) * ((m : ℝ) + 1) ^ s / ((m : ℝ) * ((m : ℝ) + 1))
      + ((j : ℝ) + 1) * ((T : ℝ) + 2) ^ s / ((T : ℝ) + 1)
      ≤ ((j : ℝ) + 2) * ((j : ℝ) + 1) ^ (s - 1) / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have htel := tel_sum s j hs1 T hjT.le
  have hterm : ∀ m ∈ Finset.Ioc j T,
      ((j : ℝ) + 1) * ((m : ℝ) + 1) ^ s / ((m : ℝ) * ((m : ℝ) + 1))
        ≤ ((j : ℝ) + 2) * ((m : ℝ) + 1) ^ (s - 2) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have hm0 : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have e : ((m : ℝ) + 1) ^ s = ((m : ℝ) + 1) ^ (s - 2) * ((m : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hm1]; norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have hp : 0 ≤ ((m : ℝ) + 1) ^ (s - 2) := by positivity
    have : ((j : ℝ) + 1) * ((m : ℝ) + 1) ≤ ((j : ℝ) + 2) * m := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hp hm1.le)
    nlinarith
  have hT : ((j : ℝ) + 1) * ((T : ℝ) + 2) ^ s / ((T : ℝ) + 1)
      ≤ ((j : ℝ) + 2) * (((T : ℝ) + 1) ^ (s - 1) / (1 - s)) := by
    have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
    have hjT' : (j : ℝ) + 1 ≤ T := by exact_mod_cast hjT
    have e : ((T : ℝ) + 2) ^ s = ((T : ℝ) + 2) ^ (s - 1) * ((T : ℝ) + 2) := by
      rw [Real.rpow_sub_one (by positivity)]; field_simp
    have m1 : ((T : ℝ) + 2) ^ (s - 1) ≤ ((T : ℝ) + 1) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have m2 : ((T : ℝ) + 1) ^ (s - 1) ≤ ((T : ℝ) + 1) ^ (s - 1) / (1 - s) := by
      rw [le_div_iff₀ h1s]; have : 0 ≤ ((T : ℝ) + 1) ^ (s - 1) := by positivity
      nlinarith
    have hp : 0 ≤ ((T : ℝ) + 2) ^ (s - 1) := by positivity
    rw [e, div_le_iff₀ (by positivity)]
    have : ((j : ℝ) + 1) * ((T : ℝ) + 2) ≤ ((j : ℝ) + 2) * ((T : ℝ) + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left this hp
    have h3 : ((j : ℝ) + 2) * ((T : ℝ) + 2) ^ (s - 1) ≤
        ((j : ℝ) + 2) * (((T : ℝ) + 1) ^ (s - 1) / (1 - s)) :=
      mul_le_mul_of_nonneg_left (m1.trans m2) (by linarith)
    nlinarith
  calc _ ≤ ∑ m ∈ Finset.Ioc j T, ((j : ℝ) + 2) * ((m : ℝ) + 1) ^ (s - 2)
        + ((j : ℝ) + 2) * (((T : ℝ) + 1) ^ (s - 1) / (1 - s)) :=
          add_le_add (Finset.sum_le_sum hterm) hT
    _ = ((j : ℝ) + 2) * (∑ m ∈ Finset.Ioc j T, ((m : ℝ) + 1) ^ (s - 2) +
          ((T : ℝ) + 1) ^ (s - 1) / (1 - s)) := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ ((j : ℝ) + 2) * (((j : ℝ) + 1) ^ (s - 1) / (1 - s)) :=
        mul_le_mul_of_nonneg_left htel (by linarith)
    _ = _ := by ring

lemma sum_Str_succ (X : ℝ) (j P n : ℕ) (f : List ℕ → ℝ) :
    ∑ p ∈ Str X j P (n + 1), f p = f [] + ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊,
      ∑ q ∈ Str X m (P * m) n, f (m :: q) := by
  rw [Str, Finset.sum_insert, Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ h
    exact (List.cons.inj h).2
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨q, _, rfl⟩ := hx
    obtain ⟨q', _, h⟩ := hx'
    exact hab (List.cons.inj h).1.symm
  · simp

lemma wt_nil (X : ℝ) (j P : ℕ) :
    wt X j P [] = ((j : ℝ) + 1) / (((max ⌊X / (P : ℝ)⌋₊ j : ℕ) : ℝ) + 1) := by
  simp [wt]

lemma wt_cons (X : ℝ) (j P m : ℕ) (q : List ℕ) :
    wt X j P (m :: q) = ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * wt X m (P * m) q := by
  simp only [wt, List.prod_cons, List.getLastD_cons, Nat.cast_mul]
  rw [mul_assoc (P : ℝ)]
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  generalize ((max _ _ : ℕ) : ℝ) = M
  generalize ((q.prod : ℕ) : ℝ) = Q
  rw [div_mul_div_comm,
    show (m : ℝ) * (m + 1) * (Q * (M + 1)) = (m * Q * (M + 1)) * (m + 1) by ring,
    mul_div_mul_right _ _ h1]

lemma one_le_B (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ (n k : ℕ), lam * n < 1 → 1 ≤ B lam k n := by
  intro n
  induction n with
  | zero => intro k _; simp [B]
  | succ n ih =>
    intro k h
    push_cast at h
    rw [B]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : 1 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) / (1 - lam * ((n : ℝ) + 1)) := by
      rw [le_div_iff₀ (by linarith)]
      have : 0 ≤ lam * ((n : ℝ) + 1) := by positivity
      nlinarith
    exact one_le_mul_of_one_le_of_one_le h2 (ih (k + 1) (by nlinarith))

lemma inv_one_sub_le_exp (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / (1 - x) ≤ Real.exp (x + x ^ 2) := by
  rw [div_le_iff₀ (by linarith)]
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hE := Real.quadratic_le_exp_of_nonneg hy
  have h1 : 0 ≤ 1 - x := by linarith
  have := mul_le_mul_of_nonneg_right hE h1
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hpoly : 1 ≤ (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) := by
    have hg : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by nlinarith
    nlinarith [mul_nonneg hx2 hg]
  linarith

lemma B_le_gen (lam : ℝ) (hlam : 0 ≤ lam) : ∀ (n k : ℕ), lam * n ≤ 1 / 2 →
    B lam k n ≤ ((k : ℝ) + n + 1) / ((k : ℝ) + 1) *
      Real.exp (lam * n * (n + 1) / 2 + n * (lam * n) ^ 2) := by
  intro n
  induction n with
  | zero => intro k _; simp [B, div_self (by positivity : (k : ℝ) + 1 ≠ 0)]
  | succ n ih =>
    intro k h
    push_cast at h
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have h' : lam * n ≤ 1 / 2 := by nlinarith
    have ih' := ih (k + 1) h'
    have hx0 : 0 ≤ lam * ((n:ℝ) + 1) := by positivity
    have hinv := inv_one_sub_le_exp _ hx0 h
    rw [B]
    push_cast at ih' ⊢
    have hB0 : 0 ≤ B lam (k + 1) n := by
      have := one_le_B lam hlam n (k + 1) (by linarith); linarith
    have hq0 : 0 ≤ ((k:ℝ) + 2) / ((k:ℝ) + 1) := by positivity
    calc ((k:ℝ) + 2) / ((k:ℝ) + 1) / (1 - lam * ((n:ℝ) + 1)) * B lam (k + 1) n
        = ((k:ℝ) + 2) / ((k:ℝ) + 1) * (1 / (1 - lam * ((n:ℝ) + 1))) * B lam (k + 1) n := by
          ring
      _ ≤ ((k:ℝ) + 2) / ((k:ℝ) + 1) *
          Real.exp (lam * ((n:ℝ) + 1) + (lam * ((n:ℝ) + 1)) ^ 2) *
          (((k:ℝ) + 1 + n + 1) / ((k:ℝ) + 1 + 1) *
            Real.exp (lam * n * (n + 1) / 2 + n * (lam * n) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv hq0) ih' hB0 (by positivity)
      _ = ((k:ℝ) + (n + 1) + 1) / ((k:ℝ) + 1) *
          Real.exp (lam * ((n:ℝ) + 1) + (lam * ((n:ℝ) + 1)) ^ 2
            + (lam * n * (n + 1) / 2 + n * (lam * n) ^ 2)) := by
          rw [Real.exp_add (lam * ((n:ℝ) + 1) + (lam * ((n:ℝ) + 1)) ^ 2)]
          generalize Real.exp (lam * ((n:ℝ) + 1) + (lam * ((n:ℝ) + 1)) ^ 2) = E1
          generalize Real.exp (lam * n * (n + 1) / 2 + n * (lam * n) ^ 2) = E2
          field_simp; ring
      _ ≤ _ := by
          gcongr ?_ * Real.exp ?_
          nlinarith [mul_nonneg hn0 (sq_nonneg (lam * n)), mul_nonneg hlam hn0]

/-- Lemma 8 (moment bound), first-crossing form. -/
theorem sum_wt_le (X lam : ℝ) (hX : 0 < X) (hlam : 0 ≤ lam) :
    ∀ (n j k P : ℕ), k ≤ j → 1 ≤ P → lam * n < 1 →
      ∑ p ∈ Str X j P n, wt X j P p ≤
        ((P : ℝ) / X) ^ lam * ((j : ℝ) + 1) ^ (lam * n) * B lam k n := by
  intro n
  induction n with
  | zero =>
    intro j k P _ _ _
    simp only [Str, Finset.sum_empty, CharP.cast_eq_zero, mul_zero, Real.rpow_zero, mul_one, B]
    positivity
  | succ n ih =>
    intro j k P hkj hP hlamn
    have hP0 : (0:ℝ) < P := by exact_mod_cast hP
    have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have hBrec : B lam k (n+1) =
        ((k : ℝ) + 2) / ((k : ℝ) + 1) / (1 - lam * ((n + 1 : ℕ) : ℝ)) *
          B lam (k + 1) n := by
      rw [B]; push_cast; ring
    have hBge := one_le_B lam hlam (n+1) k hlamn
    set s := lam * ((n + 1 : ℕ) : ℝ) with hs
    have hs' : s = lam * n + lam := by rw [hs]; push_cast; ring
    have hlamn0 : 0 ≤ lam * n := mul_nonneg hlam hn0
    have hlamn' : lam * n < 1 := by linarith
    have hs0 : 0 ≤ s := by linarith
    have hlams : lam ≤ s := by linarith
    have hs1 : 0 < 1 - s := by linarith
    set c := ((P : ℝ) / X) ^ lam with hc
    have hc0 : 0 ≤ c := by positivity
    set B' := B lam (k + 1) n with hB'
    have hB1 : 1 ≤ B' := one_le_B lam hlam n (k+1) hlamn'
    have hB0 : 0 ≤ B' := by linarith
    rw [sum_Str_succ, hBrec]
    rw [hBrec] at hBge
    set T := ⌊X / (P:ℝ)⌋₊ with hT
    have hT1 : X < P * ((T:ℝ)+1) := by
      have := Nat.lt_floor_add_one (X/P); rw [div_lt_iff₀ hP0] at this; linarith
    rcases le_or_gt T j with hTj | hjT
    · have hIoc : Finset.Ioc j T = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hIoc, Finset.sum_empty, add_zero, wt_nil, ← hT, max_eq_right hTj,
        div_self (by positivity)]
      have hTj' : (T:ℝ) ≤ j := by exact_mod_cast hTj
      have h1 : 1 ≤ c * ((j:ℝ)+1)^s := by
        calc (1:ℝ) ≤ ((P:ℝ)/X * ((j:ℝ)+1)) ^ lam := by
              apply Real.one_le_rpow _ hlam
              rw [div_mul_eq_mul_div, le_div_iff₀ hX]; nlinarith
          _ = c * ((j:ℝ)+1)^lam := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ c * ((j:ℝ)+1)^s := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hlams) hc0
      calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul h1 hBge zero_le_one (by linarith)
    · rw [wt_nil, ← hT, max_eq_left hjT.le]
      have hT0 : (0:ℝ) ≤ T := T.cast_nonneg
      have hchild : ∀ m ∈ Finset.Ioc j T, ∑ q ∈ Str X m (P*m) n, wt X j P (m :: q)
          ≤ c * B' * (((j:ℝ)+1) * ((m:ℝ)+1)^s / ((m:ℝ)*((m:ℝ)+1))) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hm1 : 1 ≤ m := by omega
        have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
        simp_rw [wt_cons]
        rw [← Finset.mul_sum]
        have ih' := ih m (k+1) (P*m) (by omega) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hlamn'
        have e : (((P*m : ℕ):ℝ)/X)^lam = c * (m:ℝ)^lam := by
          push_cast; rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity)]
        rw [e] at ih'
        have hmm : (m:ℝ)^lam * ((m:ℝ)+1)^(lam * n) ≤ ((m:ℝ)+1)^s := by
          rw [hs', Real.rpow_add (by positivity), mul_comm (((m:ℝ)+1)^(lam*n))]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le (by linarith) hlam)
            (by positivity)
        have hjm : 0 ≤ ((j:ℝ)+1)/((m:ℝ)*((m:ℝ)+1)) := by positivity
        calc ((j:ℝ)+1)/((m:ℝ)*((m:ℝ)+1)) * ∑ q ∈ Str X m (P*m) n, wt X m (P*m) q
            ≤ ((j:ℝ)+1)/((m:ℝ)*((m:ℝ)+1)) * (c * (m:ℝ)^lam * ((m:ℝ)+1)^(lam*n) * B') :=
              mul_le_mul_of_nonneg_left ih' hjm
          _ = c * B' * (((j:ℝ)+1)/((m:ℝ)*((m:ℝ)+1))) *
                ((m:ℝ)^lam * ((m:ℝ)+1)^(lam*n)) := by ring
          _ ≤ c * B' * (((j:ℝ)+1)/((m:ℝ)*((m:ℝ)+1))) * ((m:ℝ)+1)^s :=
              mul_le_mul_of_nonneg_left hmm (mul_nonneg (mul_nonneg hc0 hB0) hjm)
          _ = _ := by ring
      have hroot :
          ((j:ℝ)+1)/((T:ℝ)+1) ≤ c * B' * (((j:ℝ)+1) * ((T:ℝ)+2)^s / ((T:ℝ)+1)) := by
        have h1 : 1 ≤ c * ((T:ℝ)+2)^s := by
          calc (1:ℝ) ≤ ((P:ℝ)/X * ((T:ℝ)+1)) ^ lam := by
                apply Real.one_le_rpow _ hlam
                rw [div_mul_eq_mul_div, le_div_iff₀ hX]; linarith
            _ = c * ((T:ℝ)+1)^lam := Real.mul_rpow (by positivity) (by positivity)
            _ ≤ c * ((T:ℝ)+2)^s := mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_exponent_le (by linarith) hlams).trans
                  (Real.rpow_le_rpow (by positivity) (by linarith) hs0)) hc0
        have h2 : 1 ≤ c * B' * ((T:ℝ)+2)^s := by
          calc (1:ℝ) ≤ c * ((T:ℝ)+2)^s * B' := one_le_mul_of_one_le_of_one_le h1 hB1
            _ = _ := by ring
        calc ((j:ℝ)+1)/((T:ℝ)+1) = 1 * (((j:ℝ)+1)/((T:ℝ)+1)) := by ring
          _ ≤ (c * B' * ((T:ℝ)+2)^s) * (((j:ℝ)+1)/((T:ℝ)+1)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      have hkey := wt_key_ineq j T hjT s hs0 (by linarith)
      have hkj' : (k:ℝ) ≤ j := by exact_mod_cast hkj
      have hjk : ((j:ℝ)+2)/((j:ℝ)+1) ≤ ((k:ℝ)+2)/((k:ℝ)+1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hjs : 0 ≤ c * B' * ((j:ℝ)+1)^s / (1-s) :=
        div_nonneg (mul_nonneg (mul_nonneg hc0 hB0) (by positivity)) hs1.le
      calc _ ≤ c * B' * (((j:ℝ)+1) * ((T:ℝ)+2)^s / ((T:ℝ)+1))
            + ∑ m ∈ Finset.Ioc j T,
                c * B' * (((j:ℝ)+1) * ((m:ℝ)+1)^s / ((m:ℝ)*((m:ℝ)+1))) :=
            add_le_add hroot (Finset.sum_le_sum hchild)
        _ = c * B' * (∑ m ∈ Finset.Ioc j T, ((j:ℝ)+1) * ((m:ℝ)+1)^s / ((m:ℝ)*((m:ℝ)+1))
            + ((j:ℝ)+1) * ((T:ℝ)+2)^s / ((T:ℝ)+1)) := by rw [← Finset.mul_sum]; ring
        _ ≤ c * B' * (((j:ℝ)+2) * ((j:ℝ)+1)^(s-1) / (1-s)) :=
            mul_le_mul_of_nonneg_left hkey (mul_nonneg hc0 hB0)
        _ = (c * B' * ((j:ℝ)+1)^s / (1-s)) * (((j:ℝ)+2)/((j:ℝ)+1)) := by
            rw [Real.rpow_sub_one (by positivity)]; ring
        _ ≤ (c * B' * ((j:ℝ)+1)^s / (1-s)) * (((k:ℝ)+2)/((k:ℝ)+1)) :=
            mul_le_mul_of_nonneg_left hjk hjs
        _ = _ := by ring

theorem B_le (lam : ℝ) (hlam : 0 ≤ lam) (d : ℕ) (h : lam * d ≤ 1 / 2) :
    B lam 0 d ≤ ((d : ℝ) + 1) * Real.exp (lam * d * (d + 1) / 2 + d * (lam * d) ^ 2) := by
  have := B_le_gen lam hlam d 0 h
  simpa using this

end PierceLengthMean
