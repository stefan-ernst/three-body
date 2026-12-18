module
public import ThreeBody.BlockRepair
public import ThreeBody.BlockVolume
import Mathlib.Tactic.Ring

/-! TB-70. Line arithmetic for the inverse transport. Laplace expansion
recurses only over the fixed spatial dimension, never over dates.
The specialization theorem also applies to formal local variables. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Flat
open BlockArc BlockColumns
variable {n : ℕ}

def total {α : Type} (l : List α) (f : α → Line n) := l.flatMap f
def sumFin {d : ℕ} (f : Fin d → Line n) := total (List.finRange d) f
def triple (p : Line n) := times (times p p) p

def laplace : (d : ℕ) → (Fin d → Fin d → Line n) → Line n
  | 0,_ => fixed 1
  | d+1,A => sumFin fun j => times (factor ((-1)^j.val) (A 0 j))
      (laplace d (fun a b => A a.succ (j.succAbove b)))

abbrev Rows (n : ℕ) := Coord → Coord → Line n
abbrev State (n : ℕ) := Coord → Line n

def cofactor (U : Rows n) (i j : Coord) : Line n :=
  laplace 21 fun a b =>
    if number.symm a = j then fixed (if number.symm b = i then 1 else 0)
    else U (number.symm a) (number.symm b)

def gap (z : State n) (e : Body) : Line n :=
  sumFin fun k =>
    let p := minus (pos z (right e) k) (pos z (left e) k)
    times p p

def weight (a : Start) (z : State n) : Line n :=
  let f := fun e => triple (times (factor (a (.inr e)) (z (.inr e))) (gap z e))
  times (times (f 0) (f 1)) (f 2)

def inverse (a : Start) (z : State n) (U : Rows n) : Rows n :=
  fun i j => times (weight a z) (cofactor U i j)

section
variable {R : Type} [CommRing R]

/-- Compatible substitution, without imposing ring laws on syntax. -/
structure Subst (f : Line n → R) (ρ : ℚ →+* R) : Prop where
  nil : f [] = 0
  unit : ∀ x, f (fixed x) = ρ x
  plus : ∀ p q, f (p ++ q) = f p + f q
  mul : ∀ p q, f (times p q) = f p * f q

namespace Subst
variable {f : Line n → R} {ρ : ℚ →+* R} (h : Subst f ρ)
include h

theorem scalar (x : ℚ) (p : Line n) : f (factor x p) = ρ x * f p := by
  rw [factor,h.mul,h.unit]

theorem sub (p q : Line n) : f (minus p q) = f p - f q := by
  simp [minus,h.plus,h.scalar,sub_eq_add_neg]

theorem sum {d : ℕ} (p : Fin d → Line n) : f (sumFin p) = ∑ i, f (p i) := by
  rw [← List.sum_ofFn,List.ofFn_eq_map,sumFin,total]
  generalize List.finRange d = l
  induction l <;> simp_all only [List.flatMap_nil,List.map_nil,List.sum_nil,h.nil,
    List.flatMap_cons,List.map_cons,List.sum_cons,h.plus]

theorem det (d : ℕ) (p : Fin d → Fin d → Line n) :
    f (laplace d p) = (Matrix.of fun i j => f (p i j)).det := by
  induction d with
  | zero => rw [laplace,h.unit,map_one,Matrix.det_isEmpty]
  | succ d ih =>
    rw [laplace,h.sum,Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.mul,h.scalar,ih,map_pow,map_neg,map_one]
    rfl

theorem adj (U : Rows n) (i j : Coord) :
    f (cofactor U i j) = (Matrix.of fun a b => f (U a b)).adjugate i j := by
  rw [cofactor,h.det,Matrix.adjugate_apply,← Matrix.det_submatrix_equiv_self number.symm]
  congr 1
  ext a b
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Matrix.updateRow_apply,Pi.single_apply]
  split <;> simp [h.unit,apply_ite ρ]

theorem volume (a : Start) (z : State n) :
    f (weight a z) = BlockVolume.multiplier (ρ ∘ a) (f ∘ z) := by
  have g (e : Body) : f (gap z e) = BlockVolume.gaps (f ∘ z) e := by
    simp only [gap,h.sum,h.mul,h.sub,BlockVolume.gaps,pos,Function.comp_apply,sq]
  simp only [weight,triple,h.mul,h.scalar,g,BlockVolume.multiplier,
    Fin.prod_univ_three,Function.comp_apply,pow_succ,pow_zero,one_mul]

theorem inverse_eq (a : Start) (z : State n) (U : Rows n) :
    (Matrix.of fun i j => f (inverse a z U i j)) =
      BlockVolume.multiplier (ρ ∘ a) (f ∘ z) •
        (Matrix.of fun i j => f (U i j)).adjugate := by
  ext i j
  simp only [Matrix.of_apply,inverse,h.mul,h.volume,h.adj,Matrix.smul_apply,smul_eq_mul]
end Subst
end

theorem subst_eval (j : ℕ) (t : ℚ) : Subst (eval (n := n) j t) (RingHom.id ℚ) :=
  ⟨rfl,eval_fixed j t,eval_append j t,eval_times j t⟩

theorem joined_inverse (a : Start) {z : State n} {U : Rows n}
    (hz : ∀ i, Joined (z i)) (hu : ∀ i j, Joined (U i j)) (i j : Coord) :
    Joined (inverse a z U i j) := by
  intro k hk
  have dz : eval k 1 ∘ z = eval (k+1) 0 ∘ z := funext fun b => hz b k hk
  have du : (Matrix.of fun b c => eval k 1 (U b c)) =
      Matrix.of fun b c => eval (k+1) 0 (U b c) := by
    ext b c
    exact hu b c k hk
  simp only [inverse,(subst_eval k 1).mul,(subst_eval (k+1) 0).mul,
    (subst_eval k 1).volume,(subst_eval (k+1) 0).volume,
    (subst_eval k 1).adj,(subst_eval (k+1) 0).adj,dz,du]

def kernel (U V : Rows n) (i j : Coord) : Pair n :=
  (List.finRange 21).flatMap fun k => outer (U i (number.symm k)) (V (number.symm k) j)

theorem kernel_match (U V : Rows n) (hv : ∀ i j, Joined (V i j)) (i j : Coord) :
    BlockCheck.Match (pair (kernel U V i j)) := by
  apply Seam.matching
  unfold kernel
  generalize List.finRange 21 = l
  induction l with
  | nil => exact seam_nil
  | cons k l ih => exact seam_append (seam_outer _ (hv _ _)) ih

end ThreeBody.BlockLearn.Flat
