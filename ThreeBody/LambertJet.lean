module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! TB-139. Exact arithmetic of the limiting Dirichlet jet in R23.
The analytic identification and the passage back to real endpoints are
paper arguments. Coefficients are rational, with no floating point or
compiled decision oracle. -/
@[expose] public section
namespace ThreeBody.LambertJet

-- Polynomial in s² with coefficients a + δ s b, δ² = 0.
abbrev D := ℚ × ℚ
abbrev P := List D

def add : P → P → P
  | [], q => q
  | p, [] => p
  | (a,b)::p, (c,d)::q => (a+c,b+d)::add p q

def scale (c : ℚ) (p : P) : P := p.map fun (a,b) => (c*a,c*b)

def mulD (x : D) (p : P) : P :=
  p.map fun (a,b) => (x.1*a,x.1*b+x.2*a)

def mul : P → P → P
  | [], _ => []
  | a::p, q => add (mulD a q) ((0,0)::mul p q)

-- u'' = -p with u(-1) = u(1) = 0.
def solve (p : P) : P :=
  let a := p.zipIdx.map fun ((x,y),i) =>
    let j : ℚ := 2*i+2
    (-x/((j-1)*j), -y/(j*(j+1)))
  a.foldl (fun (x,y) (u,v) => (x-u,y-v)) (0,0) :: a

-- Integral of the constant term and of s times the first variation.
def moment (p : P) : D :=
  p.zipIdx.foldl (fun (a,b) ((x,y),i) =>
    (a+2*x/(2*i+1),b+2*y/(2*i+3))) (0,0)

-- U = 2XP (the Z² term vanishes), H = U^(-3/2).
-- Store positive U coefficients newest first, H oldest first.
structure Edge where
  x : D
  z : ℚ
  inv : D
  u : List P
  h : List P

def start (x p : D) (z r : ℚ) : Edge :=
  let v := 2*(x.1*p.2+x.2*p.1)
  ⟨x,z,(1/r^2,-v/r^4),[],[[(1/r^3,-3*v/(2*r^5))]]⟩

-- Coefficient recurrence from 2UH' = -3U'H, derivative in t.
def advance (e : Edge) (p : P) : Edge :=
  let u := scale 2 (mulD e.x p) :: e.u
  let n : ℚ := u.length
  let rhs := (u.zip e.h).zipIdx.foldl (fun a ((v,w),i) =>
    add a (scale ((i:ℚ)-3*n) (mul v w))) []
  let h := scale (1/(2*n)) (mulD e.inv rhs)
  { e with u, h := e.h ++ [h] }

-- Three components P H = U H/(2X), X H and Z H.
structure Force where
  big : D
  small : P
  normal : ℚ

def force (e : Edge) : Force :=
  let h := e.h.getLast?.getD []
  let u0 : D := (1/e.inv.1,-e.inv.2/e.inv.1^2)
  let uh := (e.u.zip e.h).foldl (fun a (u,v) => add a (mul u v)) (mulD u0 h)
  let ph := mulD (1/(2*e.x.1),-e.x.2/(2*e.x.1^2)) uh
  ⟨moment ph, mulD e.x h, (moment (mulD (0,e.z) h)).2⟩

def rows : ℕ → Edge → Edge → List (List ℚ)
  | 0, _, _ => []
  | n+1, x, y =>
    let f := force x
    let g := force y
    let a := moment f.small
    let b := moment g.small
    [a.1,-b.1,2*b.1-g.big.1,f.big.2,a.2,g.big.2,b.2,f.normal,g.normal] ::
      rows n (advance x (solve g.small)) (advance y (solve f.small))

def table : List (List ℚ) :=
  [0,0,0,3,0,1,0,0,0] :: rows 8 (start (1,1) (1/2,2) 5 1) (start (-1,3) (-2,4) 6 2)

-- Generate a right inverse. Correctness of the generator is immaterial:
-- the kernel multiplies the original table by the proposed inverse.
private def reduce (r p : List ℚ) :=
  List.zipWith (fun x y => x - r.headD 0 * y) r.tail p

private def solveRows : ℕ → List (List ℚ) → List (List ℚ)
  | 0, _ => []
  | n+1, a =>
    let (before, after) := a.span fun r => r.headD 0 == 0
    let p := after.headD []
    let u := p.tail.map (· / p.headD 0)
    let b := solveRows n ((before ++ after.tail).map (reduce · u))
    let x := (u.zip b).foldl (fun r (c,v) =>
      List.zipWith (fun i j => i - c*j) r v) (u.drop n)
    x :: b

private def inverse := solveRows 9 (table.zipIdx.map fun (r,i) =>
  r ++ (List.range 9).map (fun j => if i = j then 1 else 0))

def matrix (a : List (List ℚ)) : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of fun i j => (a[i.val]?.getD [])[j.val]?.getD 0

-- Differential rows of the three mean lengths and three chord
-- squares, up to nonzero row scales. See R23 §5 for the normalizations.
def readings : List (List ℚ) :=
  [[1,0,0,3/4,-3/2,0,0,5,0], [0,1/2,0,0,0,-1/2,1/4,0,3],
   [0,0,1/2,-1,0,-1,0,0,0], [0,0,0,2,1,0,0,5,0],
   [0,0,0,0,0,4,3,0,6], [0,0,0,3,0,1,0,0,0]]

def probe (r : List ℚ) : ℚ :=
  (List.zipWith (· * ·) r [25/2,0,0,0,5,0,0,-1,0]).sum

theorem mixed : readings.map probe = [0,0,0,0,0,0] ∧
    (table.take 3).map probe = [0,0,5/8] := by decide +kernel

private def entry (i j : Fin 9) : ℚ :=
  ((List.finRange 9).map fun k => matrix table i k * matrix inverse k j).sum

set_option maxHeartbeats 6000000 in
private theorem check : (List.finRange 9).all (fun i => (List.finRange 9).all fun j =>
    entry i j == if i = j then 1 else 0) = true := by decide +kernel

theorem witness : (matrix table).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := matrix inverse)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := List.all_eq_true.mp (List.all_eq_true.mp check i (by simp)) j (by simp)
  change (entry i j == if i = j then 1 else 0) = true at h
  rw [beq_iff_eq] at h
  rw [← h, entry, ← List.sum_toFinset _ (List.nodup_finRange 9), List.toFinset_finRange]

end ThreeBody.LambertJet
