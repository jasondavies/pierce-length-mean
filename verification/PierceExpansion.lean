module

public import PierceTheorems

/-!
# The finite alternating expansion of the actual rational input
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {m : ℕ} {l : List ℕ}

def fullWord (N m : ℕ) := (cut N (N+1) m).1

theorem full_trace (hm : m ≤ N) :
    Valid 1 (N+1) (fullWord N m) ∧ Trace N m (fullWord N m) 0 ∧
      (fullWord N m).length = len N m := by
  obtain ⟨ha,hb,hc,hd⟩ := cut_grid (by omega : 1 ≤ N+1) hm
  have he : (cut N (N+1) m).2 = 0 := Nat.eq_zero_of_not_pos fun ht =>
    (Nat.lt_succ_self N).not_ge ((Nat.le_mul_of_pos_right _ ht).trans hc)
  rw [he] at hb hd
  rw [len,add_zero] at hd
  exact ⟨ha,hb,hd⟩

def seriesValue (l : List ℕ) :=
  ∑ i ∈ range l.length, (-1:ℝ)^i / ((l.take (i+1)).prod:ℝ)

theorem series_cons (a : ℕ) (l : List ℕ) :
    seriesValue (a::l) = (1-seriesValue l)/a := by
  rw [seriesValue,List.length_cons,sum_range_succ',seriesValue]
  simp only [List.take_succ_cons,List.take_zero,List.prod_cons,List.prod_nil,
    mul_one,pow_zero,Nat.cast_mul]
  rw [sub_div,sum_div,sub_eq_add_neg,← sum_neg_distrib,add_comm (1/(a:ℝ))]
  exact congrArg (· + 1/(a:ℝ)) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem reconstruct (hn : 0 < N) (hv : Valid A (N+1) l) (ha : 1 ≤ A) (h : Trace N m l 0) :
    (m:ℝ)/N = seriesValue l := by
  induction l generalizing m A with
  | nil =>
    change m = 0 at h
    simp [h,seriesValue]
  | cons a u ih =>
    rw [Trace] at h
    rw [Valid] at hv
    have hp : 0 < a := ha.trans hv.1
    have he : (N:ℝ) = a*m+(↑(N%m):ℝ) := by
      rw [← h.2.1]
      exact_mod_cast (by rw [mul_comm,Nat.div_add_mod] : N / m * m + N % m = N).symm
    rw [series_cons,← ih hv.2 (by omega) h.2.2]
    field_simp
    linarith

/-- The alternating sum in Section 1, with the digit products
taken in the order of the floor quotients. -/
theorem pierce_expansion (hm : m ∈ full N) :
    (fullWord N m).SortedLT ∧ (fullWord N m).length = len N m ∧
    (m:ℝ)/N = ∑ i ∈ range (len N m), (-1:ℝ)^i / (((fullWord N m).take (i+1)).prod:ℝ) := by
  obtain ⟨hp,he⟩ := mem_Icc.mp hm
  obtain ⟨hv,ht,hl⟩ := full_trace he
  refine ⟨valid_sorted hv,hl,?_⟩
  rw [← hl]
  exact reconstruct (hp.trans he) hv le_rfl ht


end

end Paper
end PierceResidues
