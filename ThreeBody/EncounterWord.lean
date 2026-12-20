module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-! TB-175. The two shear generators and the formula compiler of
Doron-Arad–Mossel v1, Appendix A.3. This is a semantic check; expanding
the list is not the succinct random-access construction. -/
@[expose] public section
namespace ThreeBody.EncounterWord

structure Mat where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

def one : Mat := ⟨1,0,0,1⟩
def mul (x y : Mat) : Mat :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩
def adj (x : Mat) : Mat := ⟨x.d,-x.b,-x.c,x.a⟩
def gen : Bool → Mat
  | false => ⟨1,1/6,0,1⟩
  | true => ⟨1,0,-1/6,1⟩

-- The earliest bit acts first on a column vector, hence on the right.
def run : List Bool → Mat
  | [] => one
  | b :: w => mul (run w) (gen b)

private theorem concat (v w : List Bool) :
    run (v ++ w) = mul (run w) (run v) := by
  induction v with
  | nil => simp [run,mul,one]
  | cons b v ih =>
    rw [List.cons_append,run,ih,run]
    simp only [mul,Mat.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩

inductive Expr where
  | id
  | bit (b : Bool)
  | seq (x y : Expr)
  | inv (x : Expr)

-- Each literal replacement is printed left to right in the paper.
def blocks (b : Bool) : List ℕ → List Bool
  | [] => []
  | n :: ns => List.replicate n b ++ blocks (!b) ns

def bits : Expr → Bool → List Bool
  | .id, _ => (blocks false [8,12,12,8,12,12]).reverse
  | .bit b, false => (blocks b [10,12,9,12,9,12]).reverse
  | .bit b, true => (blocks b [2,4,9,12,9,10,12,6]).reverse
  | .seq x y, false => bits y false ++ bits x false
  | .seq x y, true => bits x true ++ bits y true
  | .inv x, s => bits x (!s)

def value : Expr → Mat
  | .id => one
  | .bit b => gen b
  | .seq x y => mul (value x) (value y)
  | .inv x => adj (value x)

private theorem adj_mul (x y : Mat) :
    adj (mul x y) = mul (adj y) (adj x) := by
  simp only [adj,mul,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem expanded (x : Expr) (s : Bool) :
    run (bits x s) = if s then adj (value x) else value x := by
  induction x generalizing s with
  | id => cases s <;> decide +kernel
  | bit b => cases s <;> cases b <;> decide +kernel
  | seq x y ih jk => cases s <;> simp [bits,concat,ih,jk,value,adj_mul]
  | inv x ih => cases s <;> simp [bits,ih,value,adj]

def copies (x : Expr) : ℕ → Expr
  | 0 => .id
  | 1 => x
  | n+2 => .seq x (copies x (n+1))

def neg (x : Expr) := Expr.seq (.bit false) (.inv x)
def conj (x y : Expr) :=
  let l := Expr.bit true
  let a := Expr.seq (.inv l) (.seq (.inv (copies x 8)) (.seq (copies l 3) (copies x 3)))
  let b := Expr.seq (.inv (copies l 2)) (.seq (.inv (copies y 3)) (.seq (copies l 6) y))
  let z := Expr.inv (copies l 2)
  Expr.seq a (.seq z (.seq b (.seq z (.seq (.inv a) (.seq (copies l 4) (.inv b))))))
def disj (x y : Expr) := Expr.seq x (.seq y (.inv (conj x y)))

inductive Formula where
  | lit (b : Bool)
  | var (i : ℕ)
  | not (x : Formula)
  | and (x y : Formula)
  | or (x y : Formula)
  | all (i : ℕ) (x : Formula)
  | ex (i : ℕ) (x : Formula)

abbrev Env := ℕ → Bool
def truth (σ : Env) : Formula → Bool
  | .lit b => b
  | .var i => σ i
  | .not x => !(truth σ x)
  | .and x y => truth σ x && truth σ y
  | .or x y => truth σ x || truth σ y
  | .all i x => truth (Function.update σ i false) x && truth (Function.update σ i true) x
  | .ex i x => truth (Function.update σ i false) x || truth (Function.update σ i true) x

def literal (b : Bool) := if b then Expr.bit false else Expr.id
def compile (σ : Env) : Formula → Expr
  | .lit b => literal b
  | .var i => literal (σ i)
  | .not x => neg (compile σ x)
  | .and x y => conj (compile σ x) (compile σ y)
  | .or x y => disj (compile σ x) (compile σ y)
  | .all i x => conj (compile (Function.update σ i false) x) (compile (Function.update σ i true) x)
  | .ex i x => disj (compile (Function.update σ i false) x) (compile (Function.update σ i true) x)

def code (b : Bool) := if b then gen false else one

private def power (x : Mat) : ℕ → Mat
  | 0 => one
  | n+1 => mul x (power x n)

private theorem rep (x : Expr) (n : ℕ) : value (copies x n) = power (value x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [copies,power,mul,one]
    | succ n => rw [copies,value,ih]; rfl

set_option maxHeartbeats 1000000 in
private theorem gate {x y : Expr} {b c : Bool} (hx : value x = code b) (hy : value y = code c) :
    value (conj x y) = code (b && c) := by
  simp only [conj,value,rep,hx,hy]
  cases b <;> cases c <;> decide +kernel

private theorem other {x y : Expr} {b c : Bool} (hx : value x = code b) (hy : value y = code c) :
    value (disj x y) = code (b || c) := by
  simp only [disj,value,gate hx hy,hx,hy]
  cases b <;> cases c <;> decide +kernel

theorem correct (σ : Env) (φ : Formula) :
    run (bits (compile σ φ) false) = code (truth σ φ) := by
  rw [expanded,ite_eq_right (by decide)]
  induction φ generalizing σ with
  | lit b => cases b <;> rfl
  | var i => simp only [compile,truth]; cases σ i <;> rfl
  | not x ih =>
    simp only [compile,truth,neg,value,ih]
    cases truth σ x <;> decide +kernel
  | and x y ih jk => exact gate (ih σ) (jk σ)
  | or x y ih jk => exact other (ih σ) (jk σ)
  | all i x ih => exact gate (ih _) (ih _)
  | ex i x ih => exact other (ih _) (ih _)

end ThreeBody.EncounterWord
