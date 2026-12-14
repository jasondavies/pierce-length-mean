module

public import PiercePristine

/-!
# Charging the one-step sieve error once
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B n N h X j k : ℕ} {T ξ σ w b M : ℝ} {f : Space B}

theorem noMass.packet (hf : noMass f) (P : Packet ξ T) (c : ℕ → ℕ → ℂ) :
    noMass (P.op B c f) := by
  unfold noMass at *
  by_cases hb : 1 ≤ B
  · rw [P.op_row _ _ one_pos hb]
    refine sum_eq_zero fun a _ => ?_
    have hh : row f (source a 1) = 0 := by rw [source,Nat.gcd_one_right,Nat.div_one,hf]
    rw [hh]
    funext x
    simp [kick]
  · exact row_out _ fun h => hb (mem_Icc.mp h).2

theorem small_perturbation (s : Scale ξ T) (hs : 3/4 ≤ σ) :
    growth T (2*gamma ξ)*growth T (-0.005*ξ)*growth T (3*gamma ξ) ≤
      growth T (-0.004*ξ) * σ := by
  rw [growth_mul,growth_mul]
  have he : 1 ≤ growth T (gamma ξ) * σ := by
    nlinarith [s.cheap_const (by norm_num : (2:ℝ) ≤ 1000000)]
  refine (le_mul_of_one_le_right (growth_pos ..).le he).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr
    (by linarith [s.gamma_le,s.rho_le,s.pos])) (by linarith)

theorem Defect.advance (s : Scale ξ T) (hr : MomentReady T) (hs : 3/4 ≤ σ)
    (hw : 0 ≤ w) (hm : 0 ≤ M) {v e : Space B} (p : Defect ξ T σ j v M)
    (H : Ideal T) (he : speed σ e)
    (hb : ‖e‖ ≤ w * growth T (-0.005*ξ) * (growth T (3*gamma ξ)*(σ^j*M))) :
    Defect ξ T σ (j+1) (e + (w:ℂ) • H.map B v) (w*M) := by
  constructor
  intro U k
  have hp : 0 ≤ σ := by linarith
  obtain ⟨L,hL⟩ := idealRun_linear (B := B) U k
  rw [← hL,map_add,map_smul,hL,hL,← idealRun_prepend]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  have h1 := (ideal_bound s hr U e hs he k).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (pow_nonneg hp k)) (growth_pos ..).le)
  have h2 := mul_le_mul_of_nonneg_left (p.future (prepend H U) (k+1)) hw
  refine (add_le_add h1 h2).trans ?_
  have h3 := mul_le_mul_of_nonneg_right (small_perturbation s hs)
    (by positivity : 0 ≤ w * σ^j * σ^k * M)
  rw [Nat.cast_succ,pow_add σ j (k+1),pow_add σ (j+1) k,pow_succ,pow_succ]
  linarith only [h3]

theorem LowFit.advance (s : Scale ξ T) (hr : MomentReady T) (hs : 3/4 ≤ σ)
    (hw : 0 ≤ w) (hm : 0 ≤ M) (hj : (j:ℝ) ≤ T^20)
    (p : LowFit ξ T σ j f M b) (hf : speed σ f)
    (H : Ideal T) {F : Space B} (hF : speed σ F)
    (he : ‖F - (w:ℂ) • H.map B f‖ ≤ w * growth T (-0.005 * ξ) * ‖f‖) :
    LowFit ξ T σ (j+1) F (w*M) (w*b) := by
  have hh := p.now s (by linarith) hj hm
  obtain ⟨u,v,eq,hu,hv⟩ := p
  have hd := he.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hw (growth_pos ..).le))
  have hi : speed σ (H.map B f) := hf.imp_right (model_centered H.u)
  exact ⟨_,_,by rw [eq,map_add,smul_add]; abel,hu.next H hw,
    Defect.advance s hr hs hw hm hv H (hF.sub (hi.smul _)) hd⟩

def SieveScale.ideal (s : SieveScale N ξ T) (ω : Weight N) (hn : 0 < n)
    (hN : n ∣ N) (hh : h ∣ n) (hx : 0 < X) : Ideal T :=
  ⟨symbol T ω n h X,symbol_bound ω hn hN hh s.number hx,fun _ _ => symbol_high ω n h X⟩

theorem Slot.step_low (J : Slot ξ T) (s : SieveScale N ξ T) (hr : MomentReady T)
    (ω : Weight N) (hn : 0 < n) (hN : n ∣ N) (hh : h ∣ n)
    (hc : log h ≤ rho ξ*T) (hx : J.R ≤ X) (hs : 3/4 ≤ σ)
    (hm : 0 ≤ M) (hj : (j:ℝ) ≤ T^20) (p : LowFit ξ T σ j f M b) (hf : speed σ f) :
    LowFit ξ T σ (j+1) (bottom B T (J.meanMap B ω n h f)) (share n h*M) (share n h*b) :=
  LowFit.advance s.toScale hr hs (share_nonneg ..) hm hj p hf
    (s.ideal ω hn hN hh ((J.pos.trans J.order).trans_le hx))
    (hf.imp_right fun h => (noMass.packet h J.packet _).restrict _)
    (J.low_error ω s hn hN hh hc hx f)

end

end Paper
end PierceResidues
