module

public import PierceDirect
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Recovering the starting gcd by inversion on subgrids

An arbitrary test at the original denominator is expanded into terms
indexed by b | N. Each term is tested on the whole grid of denominator
N/b and has cost τ(b)/b. This works for every statistic of the word.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ArithmeticFunction

noncomputable section

variable {N b m X : ℕ}

theorem cut_scale (hb : 0 < b) (N X m : ℕ) :
    cut (b*N) X (b*m) = ((cut N X m).1, b * (cut N X m).2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [cut]
    | succ m =>
      have hm := Nat.succ_pos m
      obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hb hm).ne'
      change b * (m+1) = k+1 at e
      rw [e, cut, cut, ← e, Nat.mul_div_mul_left _ _ hb, Nat.mul_mod_mul_left,
        ih _ (Nat.mod_lt N hm)]
      split <;> rfl

theorem digits_scale (hb : 0 < b) (N X m : ℕ) :
    digits (b*N) X (b*m) = digits N X m := by
  rw [digits, cut_scale hb]
  rfl

theorem full_scale {n : ℕ} (hb : 0 < b) (f : ℕ → ℝ) :
    ∑ m ∈ full (b*n) with b ∣ m, f m = ∑ m ∈ full n, f (b*m) := by
  symm
  refine sum_bij (fun m _ => b*m) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h) ?_
    (fun _ _ => rfl)
  · intro m hm
    obtain ⟨p,h⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hb p, Nat.mul_le_mul_left b h⟩,
      dvd_mul_right _ _⟩
  · intro x hx
    obtain ⟨h, m, rfl⟩ := mem_filter.mp hx
    obtain ⟨p, h⟩ := mem_Icc.mp h
    exact ⟨m, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left p, Nat.le_of_mul_le_mul_left h hb⟩, rfl⟩

theorem avg_scale (hN : 1 ≤ N) (hb : b ∈ N.divisors) (f : Finset ℕ → ℝ) (X : ℕ) :
    avg (full N) (fun m => if b ∣ m then f (digits N X m) else 0) =
      (1 / (b : ℝ)) * avg (full (N/b)) (fun m => f (digits (N/b) X m)) := by
  have hp := Nat.pos_of_mem_divisors hb
  have hd := Nat.dvd_of_mem_divisors hb
  generalize hn : N / b = n
  have e := Nat.eq_mul_of_div_eq_right hd hn
  subst N
  rw [avg, avg, full_card, full_card, ← sum_filter, full_scale hp, Nat.cast_mul]
  simp_rw [digits_scale hp]
  ring

/-- The coefficient of the subgrid b in a bounded test of the starting gcd. -/
def coeff (f : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ d ∈ b.divisors, (moebius d : ℝ) * f (b/d)

theorem coeff_recover (f : ℕ → ℝ) (hm : 0 < m) : ∑ b ∈ m.divisors, coeff f b = f m := by
  refine (sum_eq_iff_sum_mul_moebius_eq (f := coeff f) (g := f)).mpr ?_ m hm
  intro n _
  exact Nat.sum_divisorsAntidiagonal (fun x y => (moebius x : ℝ) * f y)

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_one_le {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  have h : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  unfold tau
  exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1,h⟩)

theorem tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n := lt_of_lt_of_le zero_lt_one (tau_one_le hn)

theorem coeff_bound (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (b : ℕ) : |coeff f b| ≤ tau b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [tau, ← mul_one (b.divisors.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul]
  have h : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans h

theorem gcd_test (hN : 1 ≤ N) (m : ℕ) (f : ℕ → ℝ) :
    f (m.gcd N) = ∑ b ∈ N.divisors, if b ∣ m then coeff f b else 0 := by
  rw [← sum_filter]
  have h : {b ∈ N.divisors | b ∣ m} = (m.gcd N).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd (Nat.ne_of_gt hN) (Nat.gcd_dvd_right m N)]
    refine filter_congr fun b hb => ?_
    rw [Nat.dvd_gcd_iff, and_iff_left (Nat.dvd_of_mem_divisors hb)]
  rw [h, coeff_recover f (Nat.gcd_pos_of_pos_right m hN)]

def gcdGrid (N X : ℕ) (f : ℕ → Finset ℕ → ℝ) : ℝ :=
  avg (full N) fun m => f (m.gcd N) (digits N X m)

def gcdModel (N X : ℕ) (f : ℕ → Finset ℕ → ℝ) : ℝ :=
  avg (full N) fun m => model 1 X (f (m.gcd N))

def subtest (f : ℕ → Finset ℕ → ℝ) (b : ℕ) (u : Finset ℕ) : ℝ :=
  coeff (fun d => f d u) b

theorem gcd_grid_sum (hN : 1 ≤ N) (X : ℕ) (f : ℕ → Finset ℕ → ℝ) :
    gcdGrid N X f =
     ∑ b ∈ N.divisors, (1 / (b : ℝ)) *
       avg (full (N / b)) (fun m => subtest f b (digits (N/b) X m)) := by
  rw [gcdGrid, avg]
  have e (m : ℕ) : f (m.gcd N) (digits N X m) =
      ∑ b ∈ N.divisors, if b ∣ m then subtest f b (digits N X m) else 0 :=
    gcd_test hN m (fun d => f d (digits N X m))
  simp_rw [e]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  rw [← div_eq_mul_inv]
  exact avg_scale hN hb (subtest f b) X

theorem gcd_model_sum (hN : 1 ≤ N) (X : ℕ) (f : ℕ → Finset ℕ → ℝ) :
    gcdModel N X f = ∑ b ∈ N.divisors, (1 / (b : ℝ)) * model 1 X (subtest f b) := by
  have e (m : ℕ) : model 1 X (f (m.gcd N)) =
      ∑ b ∈ N.divisors, if b ∣ m then model 1 X (subtest f b) else 0 := by
    unfold model
    have e' (u) : f (m.gcd N) u =
        ∑ b ∈ N.divisors, if b ∣ m then subtest f b u else 0 :=
      gcd_test hN m (fun d => f d u)
    simp_rw [e', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    split <;> simp_all only [mul_zero, sum_const_zero]
  rw [gcdModel, avg]
  simp_rw [e]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  rw [← div_eq_mul_inv]
  have hp : 0 < N / b :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors hb)) (Nat.pos_of_mem_divisors hb)
  have a := avg_scale hN hb (fun _ => model 1 X (subtest f b)) X
  rw [avg_const (by rw [full_card]; positivity)] at a
  exact a


/-- Distance for tests scaled by any positive constant. -/
theorem distance_scaled {α : Type*} (s : Finset ℕ) (X : ℕ)
    (g : ℕ → α) (p : Finset ℕ → α) {ε B : ℝ} (hb : 0 < B)
    (h : distanceLE (fun f => avg s (fun m => f (g m))) (fun f => model 1 X (fun u => f (p u))) ε)
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ B) :
    |avg s (fun m => f (g m)) - model 1 X (fun u => f (p u))| ≤ B * ε := by
  have b := h (fun a => f a / B) (fun a => by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul]
    exact hf a)
  have eq : avg s (fun m => f (g m) / B) = avg s (fun m => f (g m)) / B := by
    simp only [avg, div_eq_mul_inv, ← sum_mul]
    ring
  have eq' : model 1 X (fun u => f (p u) / B) = model 1 X (fun u => f (p u)) / B := by
    simp only [model, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  dsimp only at b
  rw [eq, eq', ← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb, mul_comm] at b
  exact b

def recordLawAt {α : Type*} (M X : ℕ) (r : Finset ℕ → α) (ε : ℝ) : Prop :=
  distanceLE (fun f => avg (full M) (fun m => f (r (digits M X m))))
    (fun f => model 1 X (fun u => f (r u))) ε

def jointLawAt {α : Type*} (N X : ℕ) (r : Finset ℕ → α) (ε : ℝ) : Prop :=
  distanceLE (fun f => gcdGrid N X (fun d u => f (d, r u)))
    (fun f => gcdModel N X (fun d u => f (d, r u))) ε

variable {α : Type*} {ε : ℝ} {r : Finset ℕ → α}

theorem recordLawAt.trivial (hX : 1 ≤ X) (r : Finset ℕ → α) (N : ℕ) :
    recordLawAt N X r 2 := by
  intro f hf
  have a := avg_bound (s := full N) (f := fun m => f (r (digits N X m))) (by norm_num : (0:ℝ) ≤ 1)
    (fun m _ => hf _)
  have b := model_bound le_rfl hX (f := fun u => f (r u)) (fun u _ => hf _)
  exact (abs_sub _ _).trans (by linarith)

theorem joint_invert (hN : 1 ≤ N) (E : ℕ → ℝ)
    (laws : ∀ b ∈ N.divisors, recordLawAt (N / b) X r (E b)) :
    jointLawAt N X r (∑ b ∈ N.divisors, tau b / b * E b) := by
  intro f hf
  dsimp only
  rw [gcd_grid_sum hN, gcd_model_sum hN, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b hb
  have h := Nat.pos_of_mem_divisors hb
  have aux := distance_scaled (full (N/b)) X (fun m => r (digits (N/b) X m)) r
    (tau_pos h) (laws b hb) (fun a => coeff (fun d => f (d,a)) b)
    (fun a => coeff_bound _ (fun d => hf _) _)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / b)]
  exact (mul_le_mul_of_nonneg_left aux (by positivity : (0:ℝ) ≤ 1 / b)).trans
    (le_of_eq (by ring))

theorem joint_full (hN : 1 ≤ N) (h : jointLawAt N X r ε) :
    recordLawAt N X r ε := by
  intro f hf
  have b := h (fun p => f p.2) (fun _ => hf _)
  dsimp only at b
  rw [gcdGrid, gcdModel, avg_const (by rw [full_card]; positivity)] at b
  exact b

theorem joint_reduced (hN : 1 ≤ N) (h : jointLawAt N X r ε) :
    distanceLE (fun f => avg (reduced N) (fun m => f (r (digits N X m))))
      (fun f => model 1 X (fun u => f (r u))) (N / ((reduced N).card : ℝ) * ε) := by
  intro f hf
  let g (m : ℕ) := f (r (digits N X m))
  let v := model 1 X (fun u => f (r u))
  let test (p : ℕ × α) := if p.1 = 1 then f p.2 else 0
  have err := h test (fun p => by unfold test; split; exact hf _; norm_num)
  have e : gcdGrid N X (fun d u => test (d, r u)) =
      (∑ m ∈ reduced N, g m) / N := by
    rw [gcdGrid, avg, full_card, reduced, sum_filter]
    simp only [test, g, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm N]
  have e' : gcdModel N X (fun d u => test (d, r u)) =
      ((reduced N).card : ℝ) * v / N := by
    rw [gcdModel, avg, full_card, ← nsmul_eq_mul, ← sum_const, reduced, sum_filter]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    simp only [test, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm N]
    split
    · rfl
    · simp [model]
  dsimp only at err
  rw [e, e', ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < N), div_le_iff₀
    (by positivity)] at err
  have hp := Grid.pos (s := reduced N) (.inr rfl) hN
  change |(∑ m ∈ reduced N, g m) / _ - v| ≤ _
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  field_simp
  linarith


theorem reduced_termination (hN : 1 ≤ N) (X : ℕ) :
    terminated N X (reduced N) ≤ N / ((reduced N).card : ℝ) * terminated N X (full N) := by
  have hp := Grid.pos (s := reduced N) (.inr rfl) hN
  unfold terminated avg
  rw [full_card, div_mul_div_comm, mul_comm _ (∑ _ ∈ _, _), mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by split <;> norm_num)) hp.le

theorem comparison_of_joint {D : ℕ} (hN : 1 ≤ N) (h : jointLawAt N X (record N D) ε)
    (term : terminated N X (full N) ≤ ε) {B : ℝ} (hB : 1 ≤ B)
    (hR : N / ((reduced N).card : ℝ) ≤ B) : comparisonAt N D X (B * ε) := by
  have hp : 0 ≤ ε := le_trans (by unfold terminated avg; positivity) term
  have hb := le_mul_of_one_le_left hp hB
  have ha := mul_le_mul_of_nonneg_right hR hp
  refine ⟨?_, fun f hf => (h f hf).trans hb⟩
  intro s hs
  rcases hs with rfl | rfl
  · exact ⟨fun f hf => (joint_full hN h f hf).trans hb, term.trans hb⟩
  · exact ⟨fun f hf => (joint_reduced hN h f hf).trans ha, (reduced_termination hN X).trans
      ((mul_le_mul_of_nonneg_left term (by positivity)).trans ha)⟩

end

end Paper
end PierceResidues
