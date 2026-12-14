module

public import PierceNarrow

/-!
# Leaving the low conductors with a reciprocal divisor weight
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {g k : ℕ} {F : ℕ → Space B} {w : ℕ → ℝ}

theorem count_divisible {s : Finset ℕ} (hk : 0 < k)
    (h : ∀ a ∈ s, 0 < a ∧ a ≤ R ∧ k ∣ a) : (s.card:ℝ) ≤ (R:ℝ) / k := by
  have h1 : s.card ≤ (Icc 1 (R/k)).card := by
    refine card_le_card_of_injOn (fun a => a/k) ?_ ?_
    · intro a ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h a ha).1 (h a ha).2.2) hk,
        Nat.div_le_div_right (h a ha).2.1⟩
    · intro a ha b hb he
      exact (Nat.mul_div_cancel' (h a ha).2.2).symm.trans
        ((congrArg (k * ·) he).trans (Nat.mul_div_cancel' (h b hb).2.2))
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
  refine (Nat.cast_le.mpr h1).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  exact_mod_cast Nat.div_mul_le_self R k

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

def passes (R d : ℕ) := (W.useAt R).filter fun a => e.part ω p a d ≠ 0

theorem exit_row (hd : 0 < d) (hb : d ≤ B) (hg : g ∈ d.divisors)
    (hw : ∀ m, 0 ≤ w m) (hm : 0 ≤ M) (hf : ∀ r, envelope w (F r) M)
    (R : ℕ) (v : (ZMod d)ˣ) :
    ‖∑ a ∈ W.passes ω e p R d with a.gcd d = g, row (W.single ω e p R a F) d v‖ ≤
      w (d/g) / d * (M/e.h) := by
  have hp := Nat.pos_of_mem_divisors hg
  have ht := e.positive
  have hq := quotient_pos hd (Nat.dvd_of_mem_divisors hg)
  have := NeZero.mk hd.ne'
  let s := (W.passes ω e p R d).filter fun a => a.gcd d = g
  have hc : (s.card:ℝ) ≤ (R:ℝ) / (e.h*g:ℕ) := by
    refine count_divisible (by positivity) fun a ha => ?_
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    rw [← he]
    obtain ⟨ha',hne⟩ := mem_filter.mp ha'
    exact ⟨(W.mem_use ha').1,(W.mem_use ha').2.1.le,
      route_multiple (e.selection _ _ _ _ hne).2.2⟩
  have h0 := hw (d/g)
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ =>
    1/(R:ℝ) * (w (d/g) / (↑(d/g:ℕ):ℝ) * M)) ?_).trans ?_)
  · intro a ha
    have eq : source a d = d/g := congrArg (d/·) (mem_filter.mp ha).2
    rw [single,row_transport _ _ _ hd hb,norm_mul,norm_mul,phase_norm,one_mul]
    have hl := hf (W.start a) _ (source_pos a hd) (preunit a hd v)
    rw [← eq]
    exact mul_le_mul (W.scalar_le ..) hl (norm_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  by_cases hr : R = 0
  · rw [hr,Nat.cast_zero,zero_div,zero_mul]; positivity
  rw [Nat.cast_mul,Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hg)]
  apply le_of_eq
  field_simp

theorem exit_bound (hw : ∀ m, 0 ≤ w m) (hm : 0 ≤ M) (hf : ∀ r, envelope w (F r) M) (R : ℕ) :
    envelope (fun d => ∑ m ∈ d.divisors, w m) (W.move ω e p R F) (M/e.h) := by
  intro d hd v
  dsimp only
  by_cases hb : d ≤ B
  · have he : ∀ a ∈ W.passes ω e p R d, a.gcd d ∈ d.divisors :=
      fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩
    unfold passes at he
    rw [move_eq,row_sum,← sum_reverse hd w, sum_div, sum_mul,
      ← sum_filter_of_ne (p := fun a => e.part ω p a d ≠ 0) (by
        intro a _ h hz
        apply h
        rw [single,row_transport _ _ _ hd hb,scalar,hz,mul_zero,zero_mul]),
      ← sum_fiberwise_of_maps_to he]
    exact (norm_sum_le ..).trans (sum_le_sum fun _ hg => W.exit_row ω e p hd hb hg hw hm hf R v)
  rw [row_out _ (fun h => hb (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
  exact mul_nonneg (div_nonneg (sum_nonneg fun _ _ => hw _) (by positivity)) (by positivity)

theorem exit_profile (hm : 0 ≤ M) (hf : ∀ r, envelope (profile k) (F r) M) (R : ℕ) :
    envelope (profile (k+1)) (W.move ω e p R F) (M/e.h) := by
  intro d hd v
  rw [profile_next]
  exact W.exit_bound ω e p (profile_nonneg k) hm hf R d hd v

end Window


end

end Paper
end PierceResidues
