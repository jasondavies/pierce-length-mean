module

public import PiercePeak

/-!
# Iterating divisor envelopes with cutoff independent weights
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {F G : States n B} {x y : ℝ} {k : ℕ} {w : ℕ → ℝ}

def Layer (x : ℝ) (w : ℕ → ℝ) (F : States n B) (M : ℝ) :=
  (∀ r R, bounded x (F r R)) ∧ ∃ u : Div n → ℝ, (∀ r, 0 ≤ u r) ∧ (∑ r, u r) ≤ M ∧
    ∀ r R, envelope w (F r R) (u r)

theorem Layer.mono (h : Layer x w F M) (hx : x ≤ y) (hm : M ≤ b) : Layer y w F b := by
  obtain ⟨hf,u,hu,hs,he⟩ := h
  exact ⟨fun r R => (hf r R).mono hx,u,hu,hs.trans hm,he⟩

theorem Layer.norm (h : Layer x (profile k) F M) (hr : MomentReady T)
    (hx : x ≤ 4*T) (hk : k ≤ 2) (C : ℕ) : budget C F ≤ poly T 4.51*M := by
  obtain ⟨hf,u,hu,hs,he⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (poly_pos ..).le)
  rw [mul_sum]
  exact budget_bound fun r R => (he r R).norm hr (hu r) ((hf r R).mono hx) hk

def convOne (w : ℕ → ℝ) (d : ℕ) := ∑ m ∈ d.divisors, w m

def pointOne (d : ℕ) : ℝ := if d = 1 then 1 else 0

theorem pointOne_nonneg (d : ℕ) : 0 ≤ pointOne d := ite_nonneg zero_le_one le_rfl

theorem pointOne_convolve (d : ℕ) : convOne pointOne d ≤ profile 0 d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [convOne]
  simp only [convOne,pointOne,sum_ite_eq',Nat.one_mem_divisors.mpr hd.ne',ite_true]
  exact profile_ge hd 0

theorem Layer.up {v : ℕ → ℝ} (h : Layer x w F M) (hw : ∀ d, w d ≤ v d) :
    Layer x v F M := by
  obtain ⟨hf,u,hu,hs,he⟩ := h
  refine ⟨hf,u,hu,hs,fun r R d hd t => (he r R d hd t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hw _) (by positivity)) (hu _)

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

theorem advance_size (hf : ∀ r R, bounded x (F r R)) :
    ∀ r R, bounded (x+T) (W.advance ω p F r R) := by
  intro r R
  refine bounded.sum _ fun e _ => ?_
  rw [move_eq]
  exact bounded.sum _ fun a ha => (hf _ _).move_digit _ (W.mem_use ha).1
    ((log_le_log (Nat.cast_pos.mpr (W.mem_use ha).1)
      (Nat.cast_le.mpr ((W.mem_use ha).2.1.le.trans (W.mem_use ha).2.2.1))).trans W.top)

theorem advance_layer (hd : n ∣ N) (hn : 0 < N)
    (hw : ∀ d, 0 ≤ w d) (h : Layer x w F M) :
    Layer (x+T) (convOne w) (W.advance ω p F) (harmonic N*M) := by
  obtain ⟨hf,u,hu,hs,he⟩ := h
  refine ⟨W.advance_size ω p hf,
    Fourier.charge (Edge.dst (n := n) (ξ := ξ) (T := T)) (fun e => u e.src/e.h),
    fun _ => sum_nonneg fun _ _ => div_nonneg (hu _) (by positivity),?_,?_⟩
  · rw [Fourier.charge_total]
    exact (edge_cost hu hd hn).trans (mul_le_mul_of_nonneg_left hs
      (sum_nonneg fun _ _ => by positivity))
  · intro r R
    exact envelope.sum fun e _ => W.exit_bound ω e p hw (hu _) (he _) R

theorem advance_profile (hd : n ∣ N) (hn : 0 < N) (h : Layer x (profile k) F M) :
    Layer (x+T) (profile (k+1)) (W.advance ω p F) (harmonic N*M) :=
  (W.advance_layer ω p hd hn (profile_nonneg k) h).up (fun d => (profile_next k d).symm.le)

theorem init_point {f : Div n → Space B} (hf : ∀ r, bounded 0 (f r)) :
    Layer 0 pointOne (W.frame ω f 0) (volume f) := by
  refine ⟨fun r R => (hf r).smul _,fun r => ‖f r‖,fun _ => norm_nonneg _,le_rfl,?_⟩
  intro r R d hd v
  rw [frame,row_smul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (W.init_bound R)).trans ?_
  by_cases h : d = 1
  · subst d
    simpa only [pointOne,ite_true,Nat.cast_one,div_one,one_mul] using cap_norm (f r) 1 hd v
  have h0 : row (f r) d = 0 := by
    by_contra hn
    exact (log_pos (by exact_mod_cast (show 1 < d by omega))).not_ge (hf r d hn)
  simp [h0,pointOne,h]

end Window


end

end Paper
end PierceResidues
