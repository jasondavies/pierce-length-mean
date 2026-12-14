module

public import PierceSaving

/-!
# The ordered estimate with a prescribed exceptional count on a whole scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {z : ℕ → ℂ} {f : Bundle n B} {k i l : ℕ} {J : Slot ξ T}

namespace Tiling

variable (P : Tiling D ξ T A C)

theorem clean_bound (hz : ∀ i, ‖z i‖ = 1) (so : OrderScale N ξ T)
    (hn : 0 < n) (hd : n ∣ N) (ω : Weight N)
    (hb : log B ≤ T^50) (hf : Carried Q f)
    (ht : Q*C^j ≤ B) (hj : (j:ℝ) ≤ T^20) :
    volume (batch n B (shade D z) ω A C (atCount P.clean j) f) ≤
      growth T (100*ξ) * volume f := by
  have h := P.clean_general hz so hn hd ω (σ := 1) (by norm_num) le_rfl
    (fun _ => Or.inl rfl) hb hf ht hj
  simpa only [one_pow,mul_one] using h

def RunControl (P : Tiling D ξ T A C) (n B : ℕ) (ω : Weight N) (z : ℕ → ℂ) (k : ℕ) :=
  ∀ {Q j : ℕ} {f : Bundle n B}, Carried Q f → Q*C^j ≤ B → (j:ℝ) ≤ T^20 →
    volume (batch n B (shade D z) ω A C (atCount (P.exactScore k) j) f) ≤
      runPrice ξ T k * volume f

theorem control_piece (hz : ∀ i, ‖z i‖ = 1) (s : OrderScale N ξ T)
    (hn : 0 < n) (hd : n ∣ N) (ω : Weight N) (hb : log B ≤ T^50)
    (hf : Carried Q f) (ht : Q*C^j ≤ B) (hc : (j:ℝ) ≤ T^20)
    (hJ : J ∈ P.bins) (hp : (i,l) ∈ ways k j)
    (ih : (P.back hJ).RunControl n B ω z (k-l)) :
    volume (batch n B (shade D z) ω A C (P.breakdown hJ k j (i,l)) f) ≤
      binMass J.Y J.R * (growth T (-gamma ξ) * (runPrice ξ T k * volume f)) := by
  obtain ⟨hil,hl,hk⟩ := ways_iff.mp hp
  let q := shade D z
  let g := batch n B q ω A J.Y (atCount (P.front hJ).clean i) f
  let G : Gate := fun m v => ¬ordinary ξ T m v
  let b := batch n B q ω J.Y J.R (atCount G l) g
  have hR := (P.inside _ hJ).2
  have hY := J.order.le.trans hR
  have hC := P.pos.trans_le P.order
  have h1 : Q*J.Y^i ≤ B := le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hY i).trans
    (Nat.pow_le_pow_right hC (by omega : i ≤ j)))) ht
  have h2 : Q*C^i*J.R^l ≤ B := by
    rw [mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR l))) ?_
    rw [← pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hC hil)).trans ht
  have h3 : Q*C^i*C^l*C^(j-(i+l)) ≤ B := by
    rwa [mul_assoc (Q*C^i),mul_assoc,← pow_add,← pow_add,← add_assoc,Nat.add_sub_of_le hil]
  have h4 : volume g ≤ growth T (100*ξ)*volume f :=
    (P.front hJ).clean_bound hz s hn hd ω hb hf h1
      ((Nat.cast_le.mpr (by omega : i ≤ j)).trans hc)
  have hg : Carried (Q*C^i) g := hf.group P.pos hY q ω _ _
  have h5 : volume b ≤ binMass J.Y J.R * (exp ((l:ℝ)*T/2) * volume g) :=
    hg.quoted J.pos J.stop h2 (shade_le hz D) ω G hl
  have hb' : Carried (Q*C^i*C^l) b := hg.group J.pos hR q ω _ _
  rw [P.three_batches hJ]
  refine (ih hb' h3 ((Nat.cast_le.mpr (Nat.sub_le ..)).trans hc)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h4 (exp_pos _).le) J.mass_pos.le)) (runPrice_pos ..).le) ?_
  rw [← mul_assoc (growth T (-gamma ξ))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (s.save hl hk) (volume_pos f)) J.mass_pos.le)
  ring

theorem control (hz : ∀ i, ‖z i‖ = 1) (s : OrderScale N ξ T)
    (hn : 0 < n) (hd : n ∣ N) (ω : Weight N) (hb : log B ≤ T^50) (k : ℕ) :
    P.RunControl n B ω z k := by
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    intro Q j f hf ht hj
    by_cases h0 : k = 0
    · subst k
      have he := batch_congr f (shade D z) ω (A := A) (C := C)
        (P := atCount (P.exactScore 0) j) (S := atCount P.clean j)
        (fun _ hm _ _ hu => and_congr_right fun _ => (P.score_info hm hu).1)
      rw [he,runPrice,Nat.cast_zero,mul_zero,add_zero]
      exact P.clean_bound hz s hn hd ω hb hf ht hj
    have hk := Nat.pos_of_ne_zero h0
    refine ((P.mark_unique hk j n).bound f (shade D z) ω).trans ?_
    refine le_trans ?_ (P.sum_ways s.toScale hj k
      (mul_nonneg (runPrice_pos ξ T k).le (volume_pos f)))
    refine sum_le_sum fun J hJ => ((P.breakdown_unique hJ n k j).bound f _ _).trans
      (sum_le_sum fun p hp => ?_)
    obtain ⟨i,l⟩ := p
    have hl := (ways_iff.mp hp).2.1
    exact P.control_piece hz s hn hd ω hb hf ht hj hJ hp (ih _ (by omega) _)

end Tiling


end

end Paper
end PierceResidues
