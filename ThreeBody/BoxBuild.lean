module

public import ThreeBody.BoxOracle
public import ThreeBody.BoxInterpolation
public import ThreeBody.BlockSchedule
import Mathlib.Tactic.Ring

/-! TB-67. Rational construction at common budgets, before any use
of the verifier. The exponential time mesh never occurs as a list. -/
@[expose] public section
namespace ThreeBody.BoxCheck.Build
open BlockLearn BlockTrain BlockColumns BlockArc PredictionTarget

/-- One cardinal polynomial. Tabulate each row before the next step;
expanding the two-term recursion directly would take exponential work. -/
def table (L i : ℕ) : ℕ → Fin (L+1) → ℚ
  | 0 => fun k => if k.val = 0 then 1 else 0
  | j+1 =>
    let p := table L i j
    if j = i then p else Net.tabulate fun k =>
      ((i:ℚ)/L - (j:ℚ)/L)⁻¹ *
        ((if k.val = 0 then 0 else p ⟨k.val-1,by omega⟩) - p k * ((j:ℚ)/L))

def entry (L i k : ℕ) : ℚ :=
  if h : k < L+1 then table L i (L+1) ⟨k,h⟩ else 0

open Polynomial BoxInterpolation Finset in
theorem table_eq (L i j : ℕ) (k : Fin (L+1)) :
    (table L i j k : ℝ) =
      (∏ b ∈ (range j).erase i, Lagrange.basisDivisor (node L i) (node L b)).coeff k.val := by
  induction j generalizing k with
  | zero => simp [table,coeff_one,apply_ite Rat.cast]
  | succ j ih =>
    by_cases e : j = i
    · subst j
      simp [table,range_add_one,erase_insert notMem_range_self,ih]
    rw [table,ite_eq_right e,Net.tabulate_eq,range_add_one,erase_insert_of_ne e,
      prod_insert (by simp),Lagrange.basisDivisor,mul_assoc,coeff_C_mul]
    simp only [Rat.cast_mul,Rat.cast_inv,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
      apply_ite Rat.cast,Rat.cast_zero,ih]
    cases k with
    | mk k hk =>
      cases k with
      | zero => simp [node,mul_comm]
      | succ k => simp [coeff_mul_X_sub_C,node,mul_comm]

theorem entry_eq (L i k : ℕ) (hk : k ≤ L) :
    (entry L i k : ℝ) = BoxInterpolation.row L i k := by
  rw [entry,dite_eq_left (by omega),table_eq]
  rfl

def points (L : ℕ) : (d : ℕ) → List (Fin d → ℕ)
  | 0 => [Fin.elim0]
  | d+1 =>
    let rest := points L d
    (List.range (L+1)).flatMap fun i => rest.map fun p => Fin.cons i p

def factor (L : ℕ) (i k : Key) := ∏ j, entry L (i j) (k j)

def nodeQuery (q : Cell) (rev : Bool) (L : ℕ) (i : Key) :=
  query q.μ (fun j => q.corner j + 1/2^q.B * ((i j:ℚ)/L)) (direction rev) q.p

variable {n : ℕ}
def scaledPair (a : ℚ) (p : Pair n) : Pair n :=
  p.map fun t => (t.1,t.2.1,Flat.scale a t.2.2)

/-- Each summand stays joined separately. Nonlinear tests collect all
equal launch keys (including contributions from different nodes). -/
def combine (L : ℕ) (f : Key → Arrays n) : Data n :=
  let grid := points L 12
  let nodes := grid.map fun i => (i,f i)
  let terms := nodes.flatMap fun a => grid.map fun k => (k,factor L a.1 k,a.2)
  ⟨fun l => terms.map fun t => (t.1,Flat.factor t.2.1 (t.2.2.Y l)),
   fun l b => terms.map fun t => (t.1,Flat.factor t.2.1 (t.2.2.A l b)),
   fun l b => terms.map fun t => (t.1,scaledPair t.2.1 (t.2.2.K l b))⟩

def order (q : Cell) := (q.B+q.p+16)^2
def trial (q : Cell) (j : ℕ) : Certificate :=
  let (c,b) := BlockLearn.Search.decode j
  let L := order q
  let R : ℚ := 2^L
  ⟨c.n,c.depth,fun rev => combine L (fun i => c.arrays (nodeQuery q rev L i)),
    1/R^4,1/(16*R^6),R,1/(16*R),1/(16*R^6),1/2^b⟩

def scan (q : Cell) (oracleMode : Bool) : ℕ → ℕ → Option Certificate
  | 0,_ => none
  | fuel+1,j =>
    let c := trial q j
    if check q c && (!oracleMode || robust c) then some c else scan q oracleMode fuel (j+1)

def limit (q : Cell) := ((order q)^4+(order q)^9+1)^16
def run (q : Cell) (mode : Bool := false) := scan q mode (limit q) 0

theorem guarded {q : Cell} {mode : Bool} {c : Certificate} {fuel i : ℕ}
    (out : scan q mode fuel i = some c) :
    check q c = true ∧ (mode = true → robust c = true) := by
  induction fuel generalizing i with
  | zero => simp [scan] at out
  | succ fuel ih =>
    rw [scan] at out
    split at out
    · rename_i pass
      cases out
      cases mode <;> simp_all
    · exact ih out

theorem reaches {q : Cell} {mode : Bool} {stop : ℕ}
    (ok : check q (trial q stop) = true) (extra : mode = true → robust (trial q stop) = true)
    (i fuel : ℕ) (hi : i ≤ stop) (enough : stop < i + fuel) :
    ∃ j ≤ stop, scan q mode fuel i = some (trial q j) ∧ check q (trial q j) = true ∧
      (mode = true → robust (trial q j) = true) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i pass
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at pass
      exact ⟨i,hi,rfl,pass.1,fun h => pass.2.resolve_left (by simp [h])⟩
    · have lt : i < stop := by
        by_contra! h
        have eq := le_antisymm hi h
        subst i
        cases mode <;> simp_all
      exact ih (i+1) lt (by omega)

end ThreeBody.BoxCheck.Build
