module
public import ThreeBody.BlockForm
import Mathlib.Tactic.Ring

/-! TB-70. Recover the four formal residuals from the actual arrays.
Only this bridge needs to reason about column order and the masks. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockTrain BlockColumns MvPolynomial BlockCheck
variable {n : ℕ}

def atCell (t : Axis) (j : ℕ) : Line n → P
  | [] => 0
  | a::p => rat (Flat.val a.2 0 j) * X t ^ a.1 + atCell t j p

theorem subst (t : Axis) (j : ℕ) : Flat.Subst (atCell (n := n) t j) rat := by
  have plus (p q : Line n) : atCell t j (p ++ q) = atCell t j p + atCell t j q := by
    induction p <;> simp_all [atCell,add_assoc]
  refine ⟨rfl,fun x => by simp [Flat.fixed,atCell],plus,fun p q => ?_⟩
  induction p with
  | nil => simp [Flat.times,atCell]
  | cons a p ih =>
    rw [Flat.times,List.flatMap_cons,plus,← Flat.times,ih,atCell,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [atCell]
    | cons b q ih =>
      rw [List.map_cons,atCell,ih,atCell,Flat.val_mul,map_mul,pow_add]
      ring

variable (t : Axis) (i j k : ℕ)

theorem line_eq (p : Line n) :
    form t (word n i j k) (line p) = atCell src j p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [line,List.map_cons,form,← line,ih,atCell,Net.read_map]
    have eq : (fun d : Digit => (0,d.2.1,0)) ∘ word n i j k = word n 0 j 0 := by
      funext l; simp [word,Flat.zero_bit]
    simp [term,eq,Flat.val]

theorem outer_eq (p q : Line n) :
    form t (word n i j k) (pair (Flat.outer p q)) = atCell t i p * atCell src j q := by
  induction p with
  | nil => simp [Flat.outer,atCell,pair,form]
  | cons a p ih =>
    rw [Flat.outer,List.flatMap_cons,pair,List.map_append,add,← pair,← pair,← Flat.outer,
      ih,atCell,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [atCell,pair,form]
    | cons b q ih =>
      rw [List.map_cons,pair,List.map_cons,form,← pair,ih,atCell,mul_add,Net.read_map]
      have eq : (fun d : Digit => (d.1,d.2.1,0)) ∘ word n i j k = word n i j 0 := by
        funext l; simp [word,Flat.zero_bit]
      rw [eq,← Flat.val,Flat.val_mul,Flat.val_source,Flat.val_target]
      simp [term]
      ring

abbrev Mat := Matrix Coord Coord P
def mat (t : Axis) (i : ℕ) (U : Flat.Rows n) : Mat :=
  Matrix.of fun l b => atCell t i (U l b)

theorem kernel_eq (U V : Flat.Rows n) (l b : Coord) :
    form t (word n i j k) (pair (Flat.kernel U V l b)) =
      (mat t i U * mat src j V) l b := by
  rw [Matrix.mul_apply,← number.symm.sum_comp,← List.sum_ofFn,List.ofFn_eq_map,Flat.kernel]
  generalize List.finRange 21 = s
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons,pair,List.map_append,add,← pair,← pair,outer_eq,ih]
    rfl

structure Jets where
  a : Coord → P
  z : ℕ → Coord → P
  U : Axis → ℕ → Mat

namespace Jets

def K (f : Jets) (t : Axis) (i j : ℕ) :=
  f.U t i * (BlockVolume.multiplier f.a (f.z j) • (f.U src j).adjugate)
def A (f : Jets) (q : Query) (j : ℕ) : Mat :=
  Matrix.of fun l b => rat q.σ * Flat.directional (rat ∘ q.m) (f.z j) (Pi.single b 1) l
def defect (f : Jets) (q : Query) (a r : ℚ) (j : ℕ) (l : Coord) :=
  rat q.σ * field (rat ∘ q.m) (fun b => f.z j b + rat r * X (err b)) l -
    rat a * pderiv src (f.z j l) - ∑ b, f.A q j l b * (rat r * X (err b))
def backward (f : Jets) (q : Query) (a : ℚ) (i j : ℕ) (l b : Coord) :=
  rat a * pderiv src (f.K dst i j l b) + ∑ c, f.K dst i j l c * f.A q j c b
def diagonal (f : Jets) (j : ℕ) (l b : Coord) :=
  (if l = b then (1:P) else 0) - f.K src j j l b

end Jets

variable (c : Setup) (q : Query)

def learned : Jets where
  a := rat ∘ launch q c.D
  z j := atCell src j ∘ (c.batch q).states
  U t i := mat t i (c.batch q).tangents

theorem learned_K (l b : Coord) :
    form t (word c.n i j k) (pair ((c.arrays q).K l b)) = (learned c q).K t i j l b := by
  simp only [Setup.arrays,kernel_eq,Jets.K,learned]
  unfold mat
  rw [(subst src j).inverse_eq]

theorem learned_A (l b : Coord) :
    form t (word c.n i j k) (line ((c.arrays q).A l b)) = (learned c q).A q j l b := by
  rw [line_eq]
  exact (subst src j).jacobian_eq q (c.batch q).states l b

theorem learned_defect (a r : ℚ) (l : Coord) :
    form dst (word c.n i j k) ((c.arrays q).defect q.m q.σ a r l) =
      (learned c q).defect q a r j l := by
  simp only [Arrays.defect,sub,scaled,field_eq,Arrays.trial,add,variableX,derivative,
    coords,mul,learned_A]
  simp only [line_eq]
  rfl

theorem learned_backward (a : ℚ) (l b : Coord) :
    form dst (word c.n i j k) ((c.arrays q).backward a l b) =
      (learned c q).backward q a i j l b := by
  simp only [Arrays.backward,add,scaled,derivative,coords,mul,learned_K,learned_A]
  rfl

theorem learned_diagonal (l b : Coord) :
    form dst (word c.n i j k) ((c.arrays q).diagonal l b) =
      (learned c q).diagonal j l b := by
  rw [Arrays.diagonal,sub,constant,diagonal,learned_K,Jets.diagonal]
  split <;> simp

end ThreeBody.BlockLearn.Form
