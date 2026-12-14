module

public import PierceRanks

/-!
# Resolving the divisor weights by the gcd at the previous numerator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {R A a d g n j : ℕ} {x : ℤ} {u : List ℕ} {p : Option ℤ} {l : List ℕ}

/-- All unrestricted lists of j positive factors up to R. -/
def pieces (R : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j + 1 => (Icc 1 R ×ˢ pieces R j).image fun t => t.1 :: t.2

theorem pieces_sum {M : Type*} [AddCommMonoid M] (R j : ℕ) (f : List ℕ → M) :
    ∑ u ∈ pieces R (j+1), f u = ∑ a ∈ Icc 1 R, ∑ v ∈ pieces R j, f (a :: v) := by
  rw [pieces, sum_image, sum_product]
  exact fun _ _ _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem mem_pieces (R j : ℕ) (l : List ℕ) :
    l ∈ pieces R j ↔ l.length = j ∧ ∀ a ∈ l, a ∈ Icc 1 R := by
  induction j generalizing l with
  | zero => simp [pieces]; grind
  | succ j ih =>
    cases l with
    | nil => simp [pieces]
    | cons a l =>
      simp only [pieces, mem_image, Prod.exists, mem_product, List.cons.injEq, ih,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      grind

theorem pieces_pos (h : l ∈ pieces R j) : 0 < l.prod := by
  have hh := ((mem_pieces ..).mp h).2
  exact List.prod_pos fun _ hm => (mem_Icc.mp (hh _ hm)).1

theorem pieces_harmonic (hR : 1 ≤ R) (j : ℕ) :
    ∑ u ∈ pieces R j, 1 / (u.prod:ℝ) ≤ (1 + log R)^j := by
  induction j with
  | zero => simp [pieces]
  | succ j ih =>
    rw [pieces_sum, pow_succ']
    refine le_trans ?_ (mul_le_mul (harmonic_initial hR) ih (by positivity)
      (by have := log_natCast_nonneg R; positivity))
    simp only [List.prod_cons, Nat.cast_mul, mul_sum, sum_mul, one_div, mul_inv]
    exact (sum_comm).le

def recover (p : Option ℤ) (d : ℕ) : ℕ :=
  match p with
  | none => d
  | some y => Nat.gcd d y.natAbs

def tokens (n a : ℕ) (x : ℤ) (p : Option ℤ) (g : ℕ) :=
  (choices n a x).filter fun d => recover p d = g

def charge (n : ℕ) (x : ℤ) : List ℕ → ℝ
  | [] => 1
  | a :: u => (#(choices n a x) : ℝ) * charge (denominator n a) (update n a x) u

def resolved (n : ℕ) (x : ℤ) (p : Option ℤ) : List ℕ → List ℕ → ℝ
  | [], [] => 1
  | a :: u, g :: l =>
    (#(tokens n a x p g) : ℝ) * resolved (denominator n a) (update n a x) (some x) u l
  | _, _ => 0

theorem charge_pos (n : ℕ) (x : ℤ) (hu : Valid A R u) (ha : 1 ≤ A) :
    0 < charge n x u := by
  induction u generalizing n x A with
  | nil => simp [charge]
  | cons a u ih =>
    rw [Valid] at hu
    rw [charge]
    have h : 0 < #(choices n a x) := card_pos.mpr
      ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ha.trans hu.1⟩, by simp⟩⟩
    exact mul_pos (by positivity) (ih _ _ hu.2 (Nat.succ_pos _))

theorem resolved_nonneg (n : ℕ) (x : ℤ) (p : Option ℤ) (u l : List ℕ) :
    0 ≤ resolved n x p u l := by
  induction u generalizing n x p l with
  | nil => cases l <;> simp [resolved]
  | cons a u ih =>
    cases l with
    | nil => simp [resolved]
    | cons g l => exact mul_nonneg (by positivity : 0 ≤ (#(tokens n a x p g) : ℝ)) (ih ..)

theorem recover_mem (p : Option ℤ) (hd : 0 < d) (hR : d ≤ R) :
    recover p d ∈ Icc 1 R := by
  cases p with
  | none => exact mem_Icc.mpr ⟨hd, hR⟩
  | some y => exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hd, (Nat.gcd_le_left _ hd).trans hR⟩

theorem charge_resolve (n : ℕ) (x : ℤ) (p : Option ℤ) (hu : Valid A R u) :
    charge n x u = ∑ l ∈ pieces R u.length, resolved n x p u l := by
  induction u generalizing A n x p with
  | nil => simp [charge, pieces, resolved]
  | cons a u ih =>
    have har := (mem_Ico.mp (valid_mem hu (List.mem_cons_self ..))).2.le
    have mt : ∀ d ∈ choices n a x, recover p d ∈ Icc 1 R := by
      intro d hd
      obtain ⟨hp,ha⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact recover_mem p hp (ha.trans har)
    rw [charge, List.length_cons, pieces_sum, ih _ _ (some x) (show Valid (a+1) R u from hu.2),
      card_eq_sum_card_fiberwise mt, Nat.cast_sum, sum_mul]
    simp only [resolved, tokens, mul_sum]

theorem resolved_witness (h : resolved n x p u l ≠ 0) :
    ∃ v, Witnesses n x p v l := by
  induction u generalizing n x p l with
  | nil =>
    cases l with
    | nil => exact ⟨[], trivial⟩
    | cons => simp [resolved] at h
  | cons a u ih =>
    cases l with
    | nil => simp [resolved] at h
    | cons g l =>
      rw [resolved] at h
      obtain ⟨d, hd⟩ := card_pos.mp (Nat.pos_of_ne_zero
        (Nat.cast_ne_zero.mp (left_ne_zero_of_mul h)))
      obtain ⟨hd, hg⟩ := mem_filter.mp hd
      obtain ⟨hp, ht, hc⟩ := mem_filter.mp hd
      obtain ⟨v, hv⟩ := ih (right_ne_zero_of_mul h)
      exact ⟨(a,d)::v, (mem_Icc.mp hp).1, ht, hc, hg.symm, hv⟩

theorem resolved_dvd (hn : 0 < n) (h : resolved n x none u l ≠ 0) : (l.prod : ℤ) ∣ x := by
  obtain ⟨v, hv⟩ := resolved_witness h
  exact (initial_divides hn hv).1

end

end Paper
end PierceResidues
