module

public import PierceOmissions
public import PierceTransfer

/-!
# Exact formulas on the output grid

Disintegrate a run over digit words. For a given word, each output
numerator in the scaled progression has a unique preimage. We use the
paper's residue classes only through their finite evaluations.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset
open scoped Classical

noncomputable section

variable {A Y C X D N n m k : ℕ} {u v : Finset ℕ}

def residue (n : ℕ) (u : Finset ℕ) : Cell :=
  ⟨after n u, period n (product u), constant (listed u)⟩

theorem residue_pos (n : ℕ) (hp : 0 < product u) : 0 < (residue n u).modulus :=
  Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hp)

theorem residue_coprime (hn : 0 < n) (u : Finset ℕ) :
    Nat.Coprime (after n u) (residue n u).modulus := den_period hn _

theorem residue_weight (hn : 0 < n) (hC : 0 < C) (A : ℕ) (hp : 0 < product u) :
    mass A C u * ((C:ℝ) / after n u) * (residue n u).modulus = A / (n:ℝ) := by
  have h := gain_pos hn u
  have g : (gain n u : ℝ) * after n u = n := by exact_mod_cast gain_mul_after n u
  have v : (gain n u : ℝ) * (residue n u).modulus = product u := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right n (product u)))
  have ha := after_pos hn u
  have hb := residue_pos n hp
  rw [mass, ← v, ← g]
  field_simp

theorem word_endpoint (hn : 0 < n) (hA : 1 ≤ A) (hc : A ≤ C)
    (hu : u ∈ words A C) (hk : 0 < k) (hb : C * k < after n u) :
    (k : ℤ) ≡ (after n u : ℤ) * (residue n u).phase [ZMOD ((residue n u).modulus : ℤ)] ↔
      ∃! m, m ∈ openWord n A C u ∧ output n C m = k := by
  have e := grid_iff (u := listed u) (z := k) hn hA (listed_valid hc hu)
    hk (by rw [listed_product]; exact hb)
  rw [listed_product u] at e
  rw [show ((k : ℤ) ≡ (after n u : ℤ) * (residue n u).phase [ZMOD ((residue n u).modulus : ℤ)]) =
    ((k : ℤ) ≡ (denominator n (product u) : ℤ) * constant (listed u)
       [ZMOD (period n (product u) : ℤ)]) from rfl, e]
  have hs : C * (gain n u * k) < n := by
    rw [mul_left_comm]
    exact (Nat.mul_lt_mul_of_pos_left hb (gain_pos hn u)).trans_eq (gain_mul_after n u)
  have eq (m : ℕ) :
      (0 < m ∧ A * m < n ∧ Trace n m (listed u) (gain n u * k)) ↔
      m ∈ openWord n A C u ∧ output n C m = k := by
    constructor
    · rintro ⟨hm, ha, tr⟩
      have hcut := cut_unique (listed_valid hc hu) tr hs.le
      have hd : digits n C m = u := by rw [digits, hcut]; exact listed_set _
      have out : output n C m = k := by
        rw [output, hd, hcut]
        exact Nat.mul_div_cancel_left _ (gain_pos hn _)
      exact ⟨mem_filter.mpr ⟨(mem_openStarts hA).mpr ⟨hm,ha⟩, hd,
        (output_open (hA.trans hc) ((Nat.le_mul_of_pos_left m hA).trans ha.le) hn).mpr
          (by rw [hd, out]; exact ⟨hk, hb⟩)⟩, out⟩
    · rintro ⟨hm, out⟩
      obtain ⟨h, hd, _⟩ := mem_filter.mp hm
      obtain ⟨p, b⟩ := (mem_openStarts hA).mp h
      refine ⟨p, b, ?_⟩
      rw [← hd, cut_listed hc b.le, ← out, gain_mul_output (hA.trans hc)
        ((Nat.le_mul_of_pos_left m hA).trans b.le)]
      exact (cut_spec hc b.le).2.1
  exact existsUnique_congr eq

def hits (n C : ℕ) (u : Finset ℕ) :=
  (sample (after n u) C).filter fun z =>
    z ≡ (after n u : ℤ) * (residue n u).phase [ZMOD ((residue n u).modulus : ℤ)]

theorem openWord_sum (hn : 0 < n) (hA : 1 ≤ A) (hc : A ≤ C) (hu : u ∈ words A C)
    (f : ℕ → ℂ) :
    ∑ m ∈ openWord n A C u, f (output n C m) = ∑ z ∈ hits n C u, f z.toNat := by
  have eq (m : ℕ) (hm : m ∈ openWord n A C u) :
      ∃! x, x ∈ openWord n A C u ∧ output n C x = output n C m := by
    refine ⟨m, ⟨hm, rfl⟩, ?_⟩
    rintro x ⟨hx, he⟩
    obtain ⟨ha, a, _⟩ := mem_filter.mp hm
    obtain ⟨hb, b, _⟩ := mem_filter.mp hx
    have h1 := (mem_Icc.mp (mem_filter.mp ha).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hb).1).2
    have e : digits n C x = digits n C m := b.trans a.symm
    have y := gain_mul_output (hA.trans hc) h2
    rw [he, e, gain_mul_output (hA.trans hc) h1] at y
    have tr := (cut_grid (hA.trans hc) h2).2.1
    rw [same_word (hA.trans hc) h2 h1 e, ← y] at tr
    exact inverse_unique ((cut_grid (hA.trans hc) h1).1.prod_pos (by decide)) tr
      (cut_grid (hA.trans hc) h1).2.1
  refine sum_bij (fun m _ => (output n C m : ℤ)) ?_ ?_ ?_ (fun _ _ => by simp)
  · intro m hm
    obtain ⟨ha, e, i⟩ := mem_filter.mp hm
    have h := (mem_Icc.mp (mem_filter.mp ha).1).2
    obtain ⟨p, b⟩ := (output_open (hA.trans hc) h hn).mp i
    rw [e] at b
    exact mem_filter.mpr ⟨(mem_sample (hA.trans hc)).mpr (by exact_mod_cast And.intro p b),
      (word_endpoint hn hA hc hu p b).mpr (eq m hm)⟩
  · intro m hm m' hm' e
    exact (eq m hm).unique ⟨hm,rfl⟩ ⟨hm', (Int.natCast_inj.mp e).symm⟩
  · intro z hz
    obtain ⟨hs, hg⟩ := mem_filter.mp hz
    obtain ⟨p, b⟩ := (mem_sample (hA.trans hc)).mp hs
    lift z to ℕ using p.le
    obtain ⟨m, ⟨hm, he⟩, _⟩ := (word_endpoint (k := z) hn hA hc hu
      (by exact_mod_cast p) (by exact_mod_cast b)).mp hg
    exact ⟨m, hm, by rw [he]⟩

/-- Evaluation at an arbitrary output record. -/
def atom (C : ℕ) (r : Record) (x : Cell) (F : StateTest) : ℂ :=
  (C:ℂ) / x.den * ∑ z ∈ sample x.den C, (value x.den x z : ℂ) * F ⟨r.1,r.2,z.toNat⟩

def wordAtom (D n C : ℕ) (u : Finset ℕ) (F : StateTest) :=
  atom C (record n D u) (residue n u) F

theorem sample_residue (n C : ℕ) (u : Finset ℕ) (f : ℤ → ℂ) :
    ∑ z ∈ sample (after n u) C, (value (after n u) (residue n u) z : ℂ) * f z =
      ((residue n u).modulus : ℂ) * ∑ z ∈ hits n C u, f z := by
  rw [hits, sum_filter, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [value]
  split <;> simp

theorem sample_word (hn : 0 < n) (hA : 1 ≤ A) (hc : A ≤ C) (hu : u ∈ words A C)
    (D : ℕ) (F : StateTest) :
    (mass A C u : ℂ) * wordAtom D n C u F =
      (A:ℂ) / n * ∑ m ∈ openWord n A C u, F (state D n C m) := by
  let f (z : ℕ) := F ⟨hist D u, gain n u, z⟩
  have hw := congrArg Complex.ofReal (residue_weight hn (hA.trans hc) A
    (product_pos (words_sub hA hu)))
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at hw
  have eq : ∑ m ∈ openWord n A C u, F (state D n C m) =
      ∑ z ∈ hits n C u, f z.toNat := by
    rw [← openWord_sum hn hA hc hu]
    exact sum_congr rfl fun m hm => by rw [state, (mem_filter.mp hm).2.1]
  rw [eq, wordAtom, atom]
  change _ * (_ * ∑ z ∈ sample (after n u) C, (value (after n u) (residue n u) z : ℂ) *
    f z.toNat) = _
  rw [sample_residue, ← mul_assoc, ← mul_assoc, show (residue n u).den = after n u by rfl, hw]


theorem openWord_sum_all (n : ℕ) (hA : 1 ≤ A) (hc : A ≤ C) (g : ℕ → ℂ) :
    (∑ u ∈ words A C, ∑ m ∈ openWord n A C u, g m) =
      ∑ m ∈ openStarts n A, if interior n C m then g m else 0 := by
  simp only [openWord, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have h := open_cut_mem hc ((mem_openStarts hA).mp hm).2.le
  by_cases hi : interior n C m
  · simp [hi, sum_ite_eq, h]
  · simp [hi]

theorem run_atoms (ω : Weight N) (hn : 0 < n) (hA : 1 ≤ A) (hc : A ≤ C)
    (D : ℕ) (F : StateTest) :
    runGrid ω D n A C F =
      realLaw A C (fun u => ω (product u) * wordAtom D n C u F) := by
  unfold runGrid traceTest realLaw
  rw [← openWord_sum_all n hA hc, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_left_comm (mass A C u : ℂ), sample_word hn hA hc hu, mul_left_comm (ω (product u)),
    mul_sum _ _ (ω (product u))]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [(mem_filter.mp hm).2.1]

def second (n Y : ℕ) (w : Finset ℕ) :=
  residue (after n (w.filter (· < Y))) (w.filter (fun a => ¬a < Y))

theorem split_filters (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    (u ∪ v).filter (· < Y) = u ∧ (u ∪ v).filter (fun a => ¬a < Y) = v := by
  have l (a : ℕ) (ha : a ∈ u) : a < Y := (mem_Ico.mp (mem_words.mp hu ha)).2
  have r (a : ℕ) (ha : a ∈ v) : Y ≤ a := (mem_Ico.mp (mem_words.mp hv ha)).1
  constructor <;> ext a <;> simp only [mem_filter, mem_union] <;>
    specialize l a <;> specialize r a <;> grind

theorem atom_prepend (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C)
    (D : ℕ) (F : StateTest) :
    atom C (record n D (u ∪ v)) (second n Y (u ∪ v)) F =
      wordAtom D (after n u) C v (fun s => F (s.prepend D n u)) := by
  obtain ⟨l,r⟩ := split_filters hu hv
  have hd := adjacent_disjoint hu hv
  have e : record n D (u ∪ v) = preRecord D n u (record (after n u) D v) :=
    Prod.ext (hist_union hd D) (gain_join hn hd)
  rw [second, l, r, e]
  rfl

theorem fresh_atoms (ω : Weight N) (hn : 0 < n) (hA : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C)
    (D : ℕ) (F : StateTest) :
    fresh ω D n A Y C F =
      realLaw A C (fun w => ω (product w) * atom C (record n D w) (second n Y w) F) := by
  rw [realLaw_split hA hy hc]
  unfold fresh prefixLaw realLaw
  refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
  dsimp only
  rw [run_atoms ω (after_pos hn u) (hA.trans hy) hc, realLaw, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [atom_prepend hn hu hv, product_union (adjacent_disjoint hu hv),
    ω.mul _ _ (product_pos (words_sub hA hu)) (product_pos (words_sub (hA.trans hy) hv))]
  ring

theorem pair_identity (ω : Weight N) (hn : 0 < n) (hA : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C)
    (D : ℕ) (F : StateTest) :
    runGrid ω D n A C F - fresh ω D n A Y C F =
      realLaw A C (fun w => ω (product w) *
        (atom C (record n D w) (residue n w) F - atom C (record n D w) (second n Y w) F)) := by
  rw [run_atoms ω hn hA (hy.trans hc), fresh_atoms ω hn hA hy hc]
  simp only [realLaw, wordAtom, mul_sub, sum_sub_distrib]


theorem residue_ratio (hn : 0 < n) (u : Finset ℕ) (C : ℕ) :
    (C:ℝ) / after n u * (residue n u).modulus = (C:ℝ) * product u / n := by
  have g : (gain n u : ℝ) * after n u = n := by exact_mod_cast gain_mul_after n u
  have v : (gain n u : ℝ) * (residue n u).modulus = product u := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n (product u))
  have ha := after_pos hn u
  have hp := gain_pos hn u
  rw [← v, ← g]
  field_simp

def Admissible (n : ℕ) (u : Finset ℕ) (c : Cell) : Prop :=
  c.den = after n u ∧ 0 < c.modulus ∧ Nat.Coprime c.den c.modulus ∧
    c.modulus ≤ period n (product u)

theorem residue_admissible (hn : 0 < n) (hu : 0 < product u) :
    Admissible n u (residue n u) :=
  ⟨rfl, residue_pos n hu, residue_coprime hn _, le_rfl⟩

theorem second_admissible (hn : 0 < n) (hu : 0 < product u) (Y : ℕ) :
    Admissible n u (second n Y u) := by
  let a := u.filter (· < Y)
  let b := u.filter (fun x => ¬x < Y)
  have hd : Disjoint a b := disjoint_left.mpr fun _ h1 h2 =>
    (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have eq : u = a ∪ b := (filter_union_filter_not_eq _ _).symm
  have pe : product u = product a * product b := eq ▸ product_union hd
  have p1 := Nat.pos_of_mul_pos_right (pe ▸ hu)
  have p2 := Nat.pos_of_mul_pos_left (pe ▸ hu)
  have e : after n u = after (after n a) b := (congrArg (after n) eq).trans (after_join hn hd)
  refine ⟨e.symm, residue_pos _ p2, residue_coprime (after_pos hn _) _, ?_⟩
  rw [pe, period_mul hn]
  exact Nat.le_mul_of_pos_left _ (residue_pos n p1)

theorem modulus_times_gain {c : Cell} (h : Admissible n u c) :
    gain n u * c.modulus ≤ product u :=
  (Nat.mul_le_mul_left _ h.2.2.2).trans (Nat.mul_div_le _ _)

theorem admissible_atom_bound (hn : 0 < n) (hc : 0 < C)
    {c : Cell} (h : Admissible n u c) {B : ℝ} (hB : 0 ≤ B)
    (r : Record) (F : StateTest) (hf : ∀ s, ‖F s‖ ≤ B) :
    ‖atom C r c F‖ ≤ (1 + (C:ℝ) * product u / n) * B := by
  have ha : 0 < c.den := h.1.symm ▸ after_pos hn u
  have hm := h.2.1
  let t := (sample c.den C).filter fun z => z ≡ (c.den:ℤ) * c.phase [ZMOD (c.modulus:ℤ)]
  have a : (t.card : ℝ) ≤ (c.den:ℝ) / (C * (c.modulus:ℝ)) + 1 :=
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp
      (progression ha hc hm ((c.den:ℤ) * c.phase))).1
  have b : (C:ℝ) / c.den * (c.modulus:ℝ) * (t.card : ℝ) ≤
      1 + (C:ℝ) * product u / n := by
    refine (mul_le_mul_of_nonneg_left a (by positivity :
      (0:ℝ) ≤ (C:ℝ) / c.den * c.modulus)).trans ?_
    rw [mul_add, mul_one, show (C:ℝ) / c.den * c.modulus *
      ((c.den:ℝ) / (C * (c.modulus:ℝ))) = 1 by field_simp, h.1, ← residue_ratio hn]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h.2.2.2 :
      (c.modulus:ℝ) ≤ (residue n u).modulus) (by positivity)) _
  have e : (∑ z ∈ sample c.den C, (value c.den c z : ℂ) * F ⟨r.1,r.2,z.toNat⟩) =
      (c.modulus : ℂ) * ∑ z ∈ t, F ⟨r.1,r.2,z.toNat⟩ := by
    unfold t
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [value]
    split <;> simp
  rw [atom, e, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ B (fun _ _ => hf _))) (by positivity)) ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right b hB

end

end Paper
end PierceResidues
