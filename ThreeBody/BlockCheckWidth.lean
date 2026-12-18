module
public import ThreeBody.BlockWidth
import Mathlib.Tactic.Linarith

/-! TB-70. Sizes at the six actual verification sites. Count repeated
terms, then bound both the number of keys and the dimension contracted
for each key, including the mask and the tensor square. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Size
open BlockArc BlockTrain BlockColumns
variable {n : ℕ}

def dim (a : Net n) := Fintype.card a.ι
def charge (p : Poly n) := (p.map fun t => dim t.2 + 1).sum

@[simp] theorem single (r : ℚ) : dim (Net.single (n := n) r) = 1 := by
  exact Fintype.card_unit
@[simp] theorem map (a : Net n) (f : Digit → Digit) : dim (a.map f) = dim a := rfl
@[simp] theorem prod (a b : Net n) : dim (a.times b) = dim a * dim b := by
  exact Fintype.card_prod a.ι b.ι
@[simp] theorem add (a b : Net n) : dim (a.plus b) = dim a + dim b := by
  exact Fintype.card_sum
@[simp] theorem net (a : Column n) : dim a.net = a.width := Fintype.card_fin _
@[simp] theorem empty : charge ([] : Poly n) = 0 := rfl
@[simp] theorem head (a : Power × Net n) (p : Poly n) :
    charge (a::p) = (dim a.2+1)+charge p := rfl
@[simp] theorem append (p q : Poly n) : charge (p ++ q) = charge p + charge q := by
  simp [charge]
@[simp] theorem constant (r : ℚ) : charge (Poly.const (n := n) r) = 2 := by simp [Poly.const]
@[simp] theorem var (i : Coord) : charge (Poly.varX (n := n) i) = 2 := by simp [Poly.varX]
@[simp] theorem line_eq (p : Line n) : charge (line p) = cost p := by
  simp [line,charge,cost,Function.comp_def]
@[simp] theorem pair_eq (p : Pair n) : charge (pair p) = paired p := by
  simp [pair,charge,paired,Function.comp_def]
@[simp] theorem diag (p : Poly n) : charge (Poly.diag p) = charge p := by
  simp [Poly.diag,charge,Function.comp_def]
@[simp] theorem boundary (p : Poly n) (b : Bool) :
    charge (Poly.boundary p b) = charge p := by simp [Poly.boundary,charge,Function.comp_def]
@[simp] theorem scaled (r : ℚ) (p : Poly n) : charge (Poly.scale r p) = charge p := by
  simp [Poly.scale,Poly.mul,Poly.const,charge,Function.comp_def]
@[simp] theorem subtract (p q : Poly n) :
    charge (Poly.sub p q) = charge p + charge q := by simp [Poly.sub]

theorem deriv (p : Poly n) : charge (Poly.derivV p) ≤ charge p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [Poly.derivV,List.filter_cons]
    unfold Poly.derivV at ih
    split <;> simp only [List.map_cons,head,prod,single,one_mul] <;> omega

theorem mul (p q : Poly n) : charge (Poly.mul p q) ≤ charge p * charge q := by
  induction p with
  | nil => simp [Poly.mul]
  | cons a p ih =>
    rw [Poly.mul,List.flatMap_cons,append,head,add_mul]
    refine Nat.add_le_add ?_ ih
    clear ih
    induction q with
    | nil => simp
    | cons b q ih =>
      rw [List.map_cons,head,head,mul_add,prod]
      exact Nat.add_le_add (by nlinarith) ih

theorem three {B : ℕ} {f : Body → Poly n} (h : ∀ i, charge (f i) ≤ B) :
    charge (sum3 f) ≤ 3*B := by
  rw [sum3,append,append]
  have := h 0
  have := h 1
  have := h 2
  omega

theorem coords {B : ℕ} {f : Coord → Poly n} (h : ∀ i, charge (f i) ≤ B) :
    charge (sumZ f) ≤ 21*B := by
  rw [sumZ,append,append]
  refine (Nat.add_le_add (Nat.add_le_add
    (three fun _ => three fun _ => h _) (three fun _ => three fun _ => h _))
    (three fun _ => h _)).trans ?_
  omega

def fieldSize (W : ℕ) := W + 3*(2+(W+W)*(W*W*W)) + W*W*W*(3*((W+W)*(W+W)))

theorem field {W : ℕ} {z : Coord → Poly n} (hz : ∀ i, charge (z i) ≤ W)
    (m : Body → ℚ) (i : Coord) : charge (rhs m z i) ≤ fieldSize W := by
  have c (e) : charge (cube (z e)) ≤ W*W*W :=
    (mul _ _).trans (Nat.mul_le_mul ((mul _ _).trans (Nat.mul_le_mul (hz e) (hz e))) (hz e))
  rw [fieldSize]
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · exact (hz _).trans (by omega)
  · refine le_trans ?_ (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    rw [rhs]
    refine three fun j => ?_
    split
    · rw [constant]; omega
    refine (mul _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
    rw [scaled,subtract]
    exact Nat.mul_le_mul (Nat.add_le_add (hz _) (hz _)) (c _)
  · refine le_trans ?_ (Nat.le_add_left _ _)
    rw [rhs]
    refine (mul _ _).trans (Nat.mul_le_mul ?_ (three fun j => (mul _ _).trans ?_))
    · rw [scaled]; exact c _
    · rw [subtract,subtract]
      exact Nat.mul_le_mul (Nat.add_le_add (hz _) (hz _)) (Nat.add_le_add (hz _) (hz _))

theorem keys (p : Poly n) : (Poly.keys p).card ≤ charge p := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [List.length_cons,head]; omega

theorem collected (p : Poly n) (e : Power) : dim (Poly.coeff e p) ≤ charge p + 1 := by
  induction p with
  | nil => simp [Poly.coeff]
  | cons a p ih =>
    rw [Poly.coeff,head]
    split
    · rw [add]; omega
    · omega

def Fits (mask : Net n) (p : Poly n) (B : ℕ) : Prop :=
  charge p ≤ B ∧ (Poly.keys p).card ≤ B ∧ ∀ e,
    let a := mask.times (Poly.coeff e p)
    dim (a.times a) ≤ (4*(B+1))^2

theorem fits {B : ℕ} {mask : Net n} {p : Poly n} (hm : dim mask ≤ 4)
    (hp : charge p ≤ B) : Fits mask p B := by
  refine ⟨hp,(keys _).trans hp,fun e => ?_⟩
  simp only [prod,sq]
  have h := Nat.mul_le_mul hm ((collected p e).trans (Nat.add_le_add_right hp 1))
  exact Nat.mul_le_mul h h

theorem ordered {B : ℕ} {p : Poly n} (h : charge p ≤ B) : Fits order p B :=
  fits (show Fintype.card (Fin 2) ≤ 4 by simp) h

theorem joined {B : ℕ} {p : Poly n} (h : charge p ≤ B) :
    Fits neighbor (Poly.sub (Poly.boundary p true) (Poly.boundary p false)) (B+B) := by
  apply fits
  · rw [neighbor,prod]
    change Fintype.card (Fin 2) * Fintype.card (Fin 2) ≤ 4
    simp
  · rw [subtract,boundary,boundary]; exact Nat.add_le_add h h

def defectSize (W : ℕ) := fieldSize (W+2) + W + 21*(jacSize W * 2)
def backwardSize (W : ℕ) := kernelSize W + 21*(kernelSize W * jacSize W)

structure Sites (a : BlockCheck.Candidate) (q : BlockCheck.Query) (W : ℕ) : Prop where
  stateJoin : ∀ i, let p := line (a.cores.Y i)
    Fits neighbor (Poly.sub (Poly.boundary p true) (Poly.boundary p false)) (W+W)
  kernelJoin : ∀ i j, let p := pair (a.cores.K i j)
    Fits neighbor (Poly.sub (Poly.boundary p true) (Poly.boundary p false))
      (kernelSize W + kernelSize W)
  state : ∀ i, Fits order (a.cores.defect q.m q.σ a.rate a.r i) (defectSize W)
  kernel : ∀ i j, Fits order (pair (a.cores.K i j)) (kernelSize W)
  backward : ∀ i j, Fits order (a.cores.backward a.rate i j) (backwardSize W)
  diagonal : ∀ i j, Fits order (a.cores.diagonal i j) (2+kernelSize W)

theorem sites (a : BlockCheck.Candidate) (q : BlockCheck.Query) (W : ℕ)
    (y : ∀ i, cost (a.cores.Y i) ≤ W) (A : ∀ i j, cost (a.cores.A i j) ≤ jacSize W)
    (K : ∀ i j, paired (a.cores.K i j) ≤ kernelSize W) : Sites a q W := by
  have hy (i) := (line_eq _).le.trans (y i)
  have hk (i j) := (pair_eq _).le.trans (K i j)
  refine ⟨fun i => joined (hy i),fun i j => joined (hk i j),fun i => ordered ?_,
    fun i j => ordered (hk i j),fun i j => ordered ?_,fun i j => ordered ?_⟩
  · rw [Arrays.defect,subtract,subtract,scaled,scaled]
    refine Nat.add_le_add (Nat.add_le_add (field (W := W+2) (fun b => ?_) _ _)
      ((deriv _).trans (hy i))) (coords fun b => (mul _ _).trans ?_)
    · rw [Arrays.trial,append,scaled,var]; exact Nat.add_le_add_right (hy b) _
    · rw [line_eq,scaled,var]; exact Nat.mul_le_mul_right _ (A i b)
  · rw [Arrays.backward,append,scaled]
    refine Nat.add_le_add ((deriv _).trans (hk i j)) (coords fun b => (mul _ _).trans ?_)
    rw [line_eq]
    exact Nat.mul_le_mul (hk i b) (A b j)
  · rw [Arrays.diagonal,subtract,constant,diag]
    exact Nat.add_le_add_left (hk i j) _

theorem verifier (c : Setup) (q : BlockCheck.Query) (k : ℕ) :
    Sites (c.candidate q k) q (base c) := by
  apply sites
  · exact states (c.batch q)
  · exact jac_bound q (states (c.batch q))
  · exact compiled c q

end ThreeBody.BlockLearn.Size
