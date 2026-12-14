module

public import PierceStatements
public import PierceSampling

/-!
# Open words and uniform discrepancy on the grid

Use the physical remainder before dividing by the gcd. For each admissible
word, the physical endpoints occupy an arithmetic progression of step P.
The formula counts only strict interior outputs, and so charges termination
and the endpoint N/X to discarded mass.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset

variable {A X N m y : ℕ} {u : Finset ℕ} {v : List ℕ}

def listed (u : Finset ℕ) := u.sort (· ≤ ·)

theorem sorted_valid (hX : A ≤ X) (hv : v.SortedLT)
    (hh : ∀ a ∈ v, a ∈ Ico A X) : Valid A X v := by
  induction v generalizing A with
  | nil => exact hX
  | cons a v ih =>
    have b := mem_Ico.mp (hh a List.mem_cons_self)
    obtain ⟨le, h⟩ := List.pairwise_cons.mp hv.pairwise
    exact ⟨b.1, ih b.2 (List.sortedLT_iff_pairwise.mpr h) fun c hc =>
      mem_Ico.mpr ⟨le c hc, (mem_Ico.mp (hh c (List.mem_cons_of_mem _ hc))).2⟩⟩

theorem listed_valid (hX : A ≤ X) (hu : u ∈ words A X) : Valid A X (listed u) :=
  sorted_valid hX (sortedLT_sort u) (fun _ ha => mem_words.mp hu (mem_sort _ |>.mp ha))

theorem listed_set (u : Finset ℕ) : (listed u).toFinset = u := sort_toFinset _ _

theorem listed_product (u : Finset ℕ) : (listed u).prod = product u := by
  have h := List.prod_toFinset id (sortedLT_sort u).nodup
  rw [sort_toFinset, List.map_id_fun] at h
  exact h.symm

theorem cut_listed (hX : A ≤ X) (hm : A*m ≤ N) :
    listed (digits N X m) = (cut N X m).1 :=
  (List.toFinset_sort _ (valid_sorted (cut_spec hX hm).1).nodup).mpr
    ((valid_sorted (cut_spec hX hm).1).pairwise.imp (fun h => h.le))

theorem cut_unique (hu : Valid A X v) (tr : Trace N m v y) (hy : X*y ≤ N) :
    cut N X m = (v,y) := by
  induction v generalizing A m with
  | nil =>
    change m = y at tr
    subst m
    cases y with
    | zero => rw [cut]
    | succ y =>
      rw [cut, ite_eq_right (not_lt_of_ge ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hy))]
  | cons a v ih =>
    rw [Valid] at hu
    rw [Trace] at tr
    obtain ⟨hm, he, ht⟩ := tr
    cases m with
    | zero => omega
    | succ m =>
      have h : a ∈ Ico A X := valid_mem (show Valid A X (a::v) from hu) List.mem_cons_self
      rw [cut, he, ite_eq_left (mem_Ico.mp h).2, ih hu.2 ht]

theorem endpoint_iff (hA : 1 ≤ A) (hX : A ≤ X) (hu : u ∈ words A X)
    (hy : 0 < y) (hc : X * y < N) :
    (y : ℤ) ≡ (N : ℤ) * constant (listed u) [ZMOD (product u : ℤ)] ↔
      ∃! m, 0 < m ∧ A*m < N ∧ digits N X m = u ∧ (cut N X m).2 = y := by
  let v := listed u
  have hv := listed_valid hX hu
  have he (m : ℕ) (hm : A*m < N) (hu' : digits N X m = u) (hy' : (cut N X m).2 = y) :
      Trace N m v y := by
    unfold v
    rw [← hu', cut_listed hX hm.le, ← hy']
    exact (cut_spec hX hm.le).2.1
  rw [← listed_product, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    let x := -((-1 : ℤ)^v.length * q)
    have hsq : (-1 : ℤ)^v.length * (-1 : ℤ)^v.length = 1 := by
      rw [← mul_pow]; simp
    have eq : affine N x v = y := by
      rw [affine_formula]
      have f : (-1 : ℤ)^v.length * v.prod * x =
          -(((-1 : ℤ)^v.length * (-1 : ℤ)^v.length) * (v.prod : ℤ) * q) := by
        unfold x
        ring
      rw [f, hsq]
      unfold v
      linarith
    obtain ⟨m, _, pos, hn, ht⟩ := inverse hA hv hy hc eq
    have ec := cut_unique hv ht hc.le
    refine ⟨m, ⟨pos, hn, ?_, by rw [ec]⟩, ?_⟩
    · rw [digits, ec]
      exact listed_set _
    · rintro n ⟨_, ha, ha', hy'⟩
      exact inverse_unique (hv.prod_pos hA) (he n ha ha' hy') ht
  · rintro ⟨m, ⟨_, hm, hh, hc'⟩, _⟩
    have e := (he m hm hh hc').value
    rw [affine_formula] at e
    unfold v at e
    refine ⟨-((-1 : ℤ)^(listed u).length * m), ?_⟩
    linarith

def interior (N X m : ℕ) : Prop := 0 < (cut N X m).2 ∧ X * (cut N X m).2 < N

instance (N X m : ℕ) : Decidable (interior N X m) := by unfold interior; infer_instance

def openStarts (N A : ℕ) := (full N).filter fun m => A * m < N

def openWord (N A X : ℕ) (u : Finset ℕ) :=
  (openStarts N A).filter fun m => digits N X m = u ∧ interior N X m

theorem mem_openStarts (hA : 1 ≤ A) :
    m ∈ openStarts N A ↔ 0 < m ∧ A * m < N := by
  simp only [openStarts, mem_filter, full, mem_Icc]
  have := Nat.le_mul_of_pos_left m hA
  omega

theorem openWord_count (hA : 1 ≤ A) (hX : A ≤ X) (hu : u ∈ words A X) :
    (openWord N A X u).card =
      #{z ∈ sample N X | z ≡ (N : ℤ) * constant (listed u) [ZMOD (product u : ℤ)]} := by
  have hx := hA.trans hX
  refine card_bij (fun m _ => ((cut N X m).2 : ℤ)) ?_ ?_ ?_
  · intro m hm
    obtain ⟨h, he, pos, b⟩ := mem_filter.mp hm
    obtain ⟨p, l⟩ := (mem_openStarts hA).mp h
    have aux := cut_spec hX l.le
    refine mem_filter.mpr ⟨(mem_sample hx).mpr (by exact_mod_cast And.intro pos b), ?_⟩
    apply (endpoint_iff hA hX hu pos b).mpr
    refine ⟨m, ⟨p, l, he, rfl⟩, ?_⟩
    rintro n ⟨_, hn, hu', hy⟩
    have eq : (cut N X n).1 = (cut N X m).1 := by
      rw [← cut_listed hX hn.le, ← cut_listed hX l.le, hu', he]
    have tn := (cut_spec hX hn.le).2.1
    rw [eq, hy] at tn
    exact inverse_unique (aux.1.prod_pos hA) tn aux.2.1
  · intro m hm n hn he
    obtain ⟨ha, hu', _, _⟩ := mem_filter.mp hm
    obtain ⟨hb, hv', _, _⟩ := mem_filter.mp hn
    have hl := ((mem_openStarts hA).mp ha).2.le
    have hr := ((mem_openStarts hA).mp hb).2.le
    have eq : (cut N X m).1 = (cut N X n).1 := by
      rw [← cut_listed hX hl, ← cut_listed hX hr, hu', hv']
    have tm := (cut_spec hX hl).2.1
    rw [eq, Int.natCast_inj.mp he] at tm
    exact inverse_unique ((cut_spec hX hr).1.prod_pos hA) tm (cut_spec hX hr).2.1
  · intro z hz
    obtain ⟨hs, hc⟩ := mem_filter.mp hz
    obtain ⟨hp, hb⟩ := (mem_sample hx).mp hs
    lift z to ℕ using hp.le
    have p : 0 < z := by exact_mod_cast hp
    have b : X*z < N := by exact_mod_cast hb
    obtain ⟨m, ⟨hm, hl, hu', hy⟩, _⟩ := (endpoint_iff hA hX hu p b).mp hc
    exact ⟨m, mem_filter.mpr ⟨(mem_openStarts hA).mpr ⟨hm, hl⟩, hu',
      by rw [interior, hy]; exact ⟨p, b⟩⟩, by rw [hy]⟩

theorem openWord_discrepancy (hN : 1 ≤ N) (hA : 1 ≤ A) (hX : A ≤ X) (hu : u ∈ words A X) :
    |((openWord N A X u).card : ℝ) - (N : ℝ) / (X * (product u : ℝ))| ≤ 1 := by
  rw [openWord_count hA hX hu]
  exact progression hN (hA.trans hX) (product_pos (words_sub hA hu)) _

end Paper
end PierceResidues
