module

public import EulerShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The oracle obstruction of flyryan's draft AA, with an integer physical
date and a single fixed reference transcript. This is not a running-time
bound for inputs supplied as exact rational numbers. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerTail.Precision
open Space (Triple3)
open Space.Newton Space.Tidal.Scattering Real Set

abbrev Curve := ℝ → Triple3

/-- All promises refer only to the requested closed time interval. -/
def Admissible (n : ℕ) (x v : Curve) : Prop :=
  Solves (weights M) (Icc 0 n) (fun t => unpack (x t)) (fun t => unpack (v t)) ∧
  ∀ t ∈ Icc (0:ℝ) n, Apart (x t) (19/20) ∧ ‖x t‖ ≤ 2 ∧ ‖v t‖ ≤ 2

def gap (x : Curve) (t : ℝ) := ‖(gaps (x t)).1‖
def orbit (t : ℝ) := base (-t)
def spin (t : ℝ) := -line (f (-t))

theorem reference : orbit 0 = line A ∧ spin 0 = -line B := by
  simp [orbit,spin,base,e,f,turn,side]

theorem constant (t : ℝ) : gap orbit t = 1 := by
  simp [gap,gaps,orbit,base,line,(axes (-t)).1]

theorem circular_ok (n : ℕ) : Admissible n orbit spin := by
  constructor
  · apply (solves_iff M _ _ _).mpr
    intro t _
    simp only [pack_unpack]
    have a : HasDerivAt base (line (f (-t))) (-t) :=
      (turn_rate A B (-t)).neg.prodMk ((hasDerivAt_const _ (0:Space.E)).prodMk
        (turn_rate A B (-t)))
    have b : HasDerivAt (fun u => line (f u)) (line (-e (-t))) (-t) :=
      (side_rate A B (-t)).neg.prodMk ((hasDerivAt_const _ (0:Space.E)).prodMk
        (side_rate A B (-t)))
    have d := (hasDerivAt_id' t).neg
    have x := a.scomp t d
    have v := (b.scomp t d).neg
    rw [neg_one_smul] at x
    rw [neg_one_smul,neg_neg,← circular] at v
    exact ⟨(clear _).ordinary one_pos,x,v⟩
  · intro t _
    refine ⟨(clear _).weaken (by norm_num),?_,?_⟩ <;>
      norm_num [orbit,spin,base,line,Prod.norm_def,(axes (-t)).1,(axes (-t)).2.1]

def revX (u t : ℝ) := X (u-t)
def revV (u t : ℝ) := -V (u-t)

theorem reverse_ok {u : ℝ} {n : ℕ} (hu : (n:ℝ) ≤ u) :
    Admissible n (revX u) (revV u) := by
  constructor
  · apply (solves_iff M _ _ _).mpr
    intro t ht
    simp only [pack_unpack]
    have h := sub_nonneg.mpr (ht.2.trans hu)
    obtain ⟨a,b,c⟩ := (solves_iff M _ _ _).mp solves (u-t) h
    simp only [pack_unpack] at a b c
    have d := (hasDerivAt_id' t).const_sub u
    have x := b.scomp t d
    have v := (c.scomp t d).neg
    rw [neg_one_smul] at x
    rw [neg_one_smul,neg_neg] at v
    exact ⟨a,x,v⟩
  · intro t ht
    have h := sub_nonneg.mpr (ht.2.trans hu)
    exact ⟨clearance root h,(bounded h).1,by rw [revV,norm_neg]; exact (bounded h).2⟩

/-- An answer at precision k gives each vector to absolute error 2⁻ᵏ.
The shared answer consists entirely of integers. -/
def Matches (x v : Curve) (k : ℕ) : Prop :=
  ‖x 0-line A‖ ≤ 1/2^k ∧ ‖v 0-(-line B)‖ ≤ 1/2^k

theorem matches_ref (k : ℕ) : Matches orbit spin k := by
  simp only [Matches,reference.1,reference.2,sub_self,norm_zero]
  constructor <;> positivity

def turnDate (n : ℕ) : ℝ := (⌈(n:ℝ)/(2*π)⌉₊:ℝ)*(2*π)

theorem window (n : ℕ) : (n:ℝ) ≤ turnDate n ∧ turnDate n-n < 8 := by
  have p : 0 < 2*π := by positivity
  have a := Nat.le_ceil ((n:ℝ)/(2*π))
  have b := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ n/(2*π))
  have c := mul_lt_mul_of_pos_right b p
  rw [add_mul,div_mul_cancel₀ _ p.ne'] at c
  exact ⟨(div_le_iff₀ p).mp a,by unfold turnDate; linarith [pi_lt_four]⟩

theorem align (n : ℕ) : e (turnDate n) = A ∧ f (turnDate n) = B := by
  have c : cos (turnDate n) = 1 := cos_nat_mul_two_pi _
  have s : sin (turnDate n) = 0 := by
    simpa [turnDate] using (sin_periodic.nat_mul ⌈(n:ℝ)/(2*π)⌉₊ 0)
  simp [e,f,turn,side,c,s]

theorem common {n k : ℕ} (hk : k ≤ 3*n) :
    Matches (revX (turnDate n)) (revV (turnDate n)) k := by
  have h := (window n).1
  have hp := (Nat.cast_nonneg n (α:=ℝ)).trans h
  have er : exp (-L*turnDate n) ≤ 1/2^k := by
    rw [neg_mul,exp_neg,one_div]
    apply inv_anti₀ (by positivity)
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) k).trans
    rw [← exp_nat_mul,mul_one]
    have kl : (k:ℝ) ≤ 3*n := by exact_mod_cast hk
    exact exp_le_exp.mpr (by nlinarith [limits.1])
  obtain ⟨a,b⟩ := approach hp
  rw [base,(align n).1] at a
  rw [(align n).2] at b
  unfold amp at a b
  rw [Matches,revX,revV,sub_zero,neg_sub_neg,norm_sub_rev (line B)]
  constructor <;> linarith [exp_pos (-L*turnDate n)]

theorem separated (n : ℕ) : gap (revX (turnDate n)) n < 1-2*(1/2^88) := by
  obtain ⟨a,b⟩ := window n
  let s := turnDate n-n
  have hs : 0 ≤ s := sub_nonneg.mpr a
  have u : exp (L*s) ≤ 4^32 := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos 1).le exp_unit 32)
    rw [← exp_nat_mul]
    norm_num
    nlinarith [limits.2,show s < 8 from b]
  have l := inv_anti₀ (exp_pos _) u
  change short s < _
  have d := (margin hs).1
  rw [amp,neg_mul,exp_neg] at d
  linarith

/-- A stopping transcript is sound if the reported answer works for
every promised launch consistent with every requested precision. -/
def Sound (n : ℕ) (asked : Set ℕ) (answer : ℝ) : Prop :=
  ∀ x v, Admissible n x v → (∀ k ∈ asked, Matches x v k) →
    |answer-gap x n| ≤ 1/2^88

theorem required {n : ℕ} {asked : Set ℕ} {answer : ℝ} (h : Sound n asked answer) :
    ∃ k ∈ asked, 3*n < k := by
  by_contra! bound
  have a := h orbit spin (circular_ok n) (fun k _ => matches_ref k)
  rw [constant] at a
  have b := h _ _ (reverse_ok (window n).1) (fun k hk => common (bound k hk))
  linarith [(abs_le.mp a).1,(abs_le.mp b).2,separated n]

end ThreeBody.Foundation.EulerTail.Precision
