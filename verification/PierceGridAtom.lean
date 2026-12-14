module

public import PierceComplex

/-!
# The signed mass of a single output numerator in (6.6)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {z : ℤ} {k : ℕ} {K : Finset (Finset ℕ)}

def outputTest (r : Record) (k : ℕ) : StateTest :=
  fun s => if s.record = r ∧ s.num = k then 1 else 0

theorem atom_off_record (C k : ℕ) (x : Cell) {p r : Record} (h : p ≠ r) :
    atom C p x (outputTest r k) = 0 := by
  have he (j : ℤ) : (⟨p.1,p.2,j.toNat⟩ : State).record ≠ r := h
  simp [atom,outputTest,he]

theorem atom_point (hc : 0 < C) (r : Record) (x : Cell) (hz : z ∈ sample x.den C) :
    atom C r x (outputTest r z.toNat) =
      (C:ℂ)/x.den * (value x.den x z:ℂ) := by
  have hp := ((mem_sample hc).mp hz).1
  rw [atom,sum_eq_single_of_mem z hz]
  · simp [outputTest,State.record]
  intro i hi hn
  have hi' := ((mem_sample hc).mp hi).1
  have h : i.toNat ≠ z.toNat := by omega
  simp [outputTest,h]

/-- At a fixed record, all terms of the difference use the same open grid.
The state test selects one numerator and the original removed factor. -/
theorem sampling_identity (hn : 0 < n) (ha : 1 ≤ A) (hc : 0 < C)
    (hs : K ⊆ words A C) (ω : Weight N) (D Y : ℕ) (r : Record) (hz : z ∈ sample (n/r.2) C) :
    partialExperiment ω D n A C (residue n) K (outputTest r z.toNat) -
    partialExperiment ω D n A C (second n Y) K (outputTest r z.toNat) =
      (C:ℂ)/↑(n/r.2:ℕ) * density (n/r.2) ((terms K).filter (fun i => records D n i = r))
        (cells n Y) (coeffs ω A C) z := by
  rw [← terms_eval,density,sum_filter,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  split
  next hr =>
    have h : (cells n Y i).den = n/r.2 := by
      rw [← hr]
      exact (terms_admissible hn ha hs Y hi).1
    have hm : z ∈ sample (cells n Y i).den C := by rwa [h]
    rw [hr,atom_point hc _ _ hm,h,mul_left_comm]
  next hr =>
    rw [atom_off_record _ _ _ hr,mul_zero,mul_zero]

end

end Paper
end PierceResidues
