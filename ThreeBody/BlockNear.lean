module
public import ThreeBody.BlockJetNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Propagate one common absolute input tolerance through the
fixed polynomial operations, including adjugation. `B` bounds both
arguments in first-jet norm and their error divided by `E`. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc Chart MvPolynomial

def cross (a b : ℝ) := 2*a*b
def many (ι : Type) [Fintype ι] (B : ℝ) := Fintype.card ι * B

structure Near (E B : ℝ) (x y : P) : Prop where
  left : jet x ≤ B
  right : jet y ≤ B
  close : jet (x-y) ≤ B*E

namespace Near
variable {E A B : ℝ} {x y z w : P}

theorem nonneg (h : Near E B x y) : 0 ≤ B := (nn x).trans h.left

theorem weaken (h : Near E A x y) (hE : 0 ≤ E) (ab : A ≤ B) : Near E B x y :=
  ⟨h.left.trans ab,h.right.trans ab,h.close.trans (mul_le_mul_of_nonneg_right ab hE)⟩

theorem same (hE : 0 ≤ E) (h : jet x ≤ B) : Near E B x x :=
  ⟨h,h,by rw [sub_self,jet_zero]; exact mul_nonneg ((nn x).trans h) hE⟩

theorem input (hE : 0 ≤ E) (hB : 1 ≤ B) (hy : jet y + E ≤ B)
    (h : jet (x-y) ≤ E) : Near E B x y := by
  refine ⟨?_,by linarith,h.trans (le_mul_of_one_le_left hE hB)⟩
  have := jet_add (x-y) y
  rw [sub_add_cancel] at this
  linarith

theorem add (h : Near E A x y) (g : Near E B z w) : Near E (A+B) (x+z) (y+w) := by
  refine ⟨(jet_add _ _).trans (add_le_add h.left g.left),
    (jet_add _ _).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (jet_add _ _).trans (add_le_add h.close g.close)

theorem sub (h : Near E A x y) (g : Near E B z w) : Near E (A+B) (x-z) (y-w) := by
  refine ⟨(jet_sub _ _).trans (add_le_add h.left g.left),
    (jet_sub _ _).trans (add_le_add h.right g.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (jet_sub _ _).trans (add_le_add h.close g.close)

theorem mul (h : Near E A x y) (g : Near E B z w) : Near E (cross A B) (x*z) (y*w) := by
  have le : A*B ≤ cross A B := by unfold cross; nlinarith [mul_nonneg h.nonneg g.nonneg]
  refine ⟨(jet_mul _ _).trans ((mul_le_mul h.left g.left (nn _) h.nonneg).trans le),
    (jet_mul _ _).trans ((mul_le_mul h.right g.right (nn _) h.nonneg).trans le),?_⟩
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring]
  refine (jet_add _ _).trans ((add_le_add
    ((jet_mul _ _).trans (mul_le_mul h.close g.left (nn _) ((nn _).trans h.close)))
    ((jet_mul _ _).trans (mul_le_mul h.right g.close (nn _) h.nonneg))).trans ?_)
  unfold cross
  exact le_of_eq (by ring)

theorem pow (h : Near E B x y) (hE : 0 ≤ E) (d : ℕ) : Near E ((2*B)^d) (x^d) (y^d) := by
  induction d with
  | zero => simp only [pow_zero]; exact same hE jet_one.le
  | succ d ih =>
    rw [pow_succ',pow_succ',pow_succ']
    exact h.mul ih

theorem sum {ι : Type} [Fintype ι] {p q : ι → P} (h : ∀ i, Near E B (p i) (q i)) :
    Near E (many ι B) (∑ i, p i) (∑ i, q i) := by
  have le {v : ι → P} {b : ℝ} (g : ∀ i, jet (v i) ≤ b) : jet (∑ i, v i) ≤ many ι b :=
    (jet_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ b (fun i _ => g i)).trans
      (by simp [many]))
  refine ⟨le fun i => (h i).left,le fun i => (h i).right,?_⟩
  rw [← Finset.sum_sub_distrib,many,mul_assoc]
  exact le fun i => (h i).close

theorem product {ι : Type} [Fintype ι] {p q : ι → P} (hE : 0 ≤ E)
    (h : ∀ i, Near E B (p i) (q i)) :
    Near E ((2*B)^Fintype.card ι) (∏ i, p i) (∏ i, q i) := by
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.card_empty,pow_zero]; exact same hE jet_one.le
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact (h i).mul ih

theorem basis (hE : 0 ≤ E) (hB : 1 ≤ B) (i j : Coord) :
    Near E B ((Pi.single i 1 : Coord → P) j) ((Pi.single i 1 : Coord → P) j) := by
  apply same hE
  by_cases e : j = i
  · simpa [e] using hB
  · simp [e]; linarith

def adjSize (B : ℝ) := many (Equiv.Perm Coord) (cross 1 ((2*B)^Fintype.card Coord))

theorem adj {U V : Mat} (hE : 0 ≤ E) (hB : 1 ≤ B) (h : ∀ i j, Near E B (U i j) (V i j))
    (i j : Coord) : Near E (adjSize B) (U.adjugate i j) (V.adjugate i j) := by
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply,Matrix.det_apply',Matrix.det_apply']
  refine sum fun σ => mul (same hE ?_) (product hE fun k => ?_)
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
    · simp [e]
    · have u : jet (-1) = 1 := by simpa using (jet_C (-1))
      simp [e,u]
  · simp only [Matrix.updateRow_apply]
    split
    · exact basis hE hB _ _
    · exact h _ _

def gapSize (B : ℝ) := many Body ((2*(B+B))^2)
def multSize (B : ℝ) :=
  (2*((2*cross (cross B B) (gapSize B))^3))^Fintype.card Body
def kernelSize (B : ℝ) := many Coord (cross B (cross (multSize B) (adjSize B)))

theorem multiplier {a b z w : Coord → P} (hE : 0 ≤ E)
    (ha : ∀ i, Near E B (a i) (b i)) (hz : ∀ i, Near E B (z i) (w i)) :
    Near E (multSize B) (BlockVolume.multiplier a z) (BlockVolume.multiplier b w) := by
  refine product hE fun e => pow (mul (mul (ha _) (hz _)) ?_) hE 3
  exact sum fun k => ((hz _).sub (hz _)).pow hE 2

theorem kernel {f g : Jets} {i j : ℕ} {t : Axis} (hE : 0 ≤ E) (hB : 1 ≤ B)
    (ha : ∀ l, Near E B (f.a l) (g.a l)) (hz : ∀ l, Near E B (f.z j l) (g.z j l))
    (hu : ∀ l b, Near E B (f.U t i l b) (g.U t i l b))
    (hv : ∀ l b, Near E B (f.U src j l b) (g.U src j l b)) (l b : Coord) :
    Near E (kernelSize B) (f.K t i j l b) (g.K t i j l b) := by
  simp only [Jets.K,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum fun k => (hu _ _).mul ((multiplier hE ha hz).mul (adj hE hB hv _ _))

end Near
end ThreeBody.BlockLearn.Form
