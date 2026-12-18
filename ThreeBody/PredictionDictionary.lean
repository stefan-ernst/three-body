module
public import ThreeBody.BlockFilter
import Mathlib.Data.List.FinRange

/-! TB-73 / TB-70. Variable-width dictionary operations on the binary
stack machine. Rows are explicit lists in `Fin` order. The pivot code
is zero for a hit, and one plus the first offending index for a miss. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dictionary
open Wire Fast Binary.Dense

def solve (a : Mat) (v : Dense.Vec) := applyMat (transpose (v.length,a)) v

def select (x : Dense.Vec) :=
  (((indices x.length).filter (fun j => decide (2 < |x[j]?.getD 0|))).map Nat.succ).headD 0

def update (u : Dense.Vec) (j : ℕ) (x : Dense.Vec) :=
  let q := u[j]?.getD 0 / x[j]?.getD 0
  List.ofFn fun i : Fin u.length =>
    u[i.val]?.getD 0 - q * x[i.val]?.getD 0 + if i.val = j then q else 0

def exchange (a : Mat) (j : ℕ) (x : Dense.Vec) := a.map fun u => update u j x

theorem solve_fast : Fast (mat.pair vec) vec (fun p => solve p.1 p.2) := by
  have s := ms.pair vs
  have v := snd ms vec
  have m := transpose_fast.comp (((length Scan.rat).comp v).pair (fst ms vs) s)
  exact apply_fast.comp (m.pair v s)

theorem select_fast : Fast vec unary select := by
  have s := Scan.unary.pair vs
  have test := Fraction.less.comp ((const s rat 2).pair
    (Fraction.absolute.comp (lookup Scan.rat 0)) s)
  have choices := (filterWith Scan.unary vs test).comp
    ((enumerate.comp (length Scan.rat)).pair (identity vec) vs)
  exact (head Scan.unary 0).comp ((mapList Scan.unary Scan.unary succ).comp choices)

theorem update_fast : Fast (vec.pair (unary.pair vec)) vec
    (fun p => update p.1 p.2.1 p.2.2) := by
  have t := Scan.unary.pair vs
  have r := vs.pair t
  have s := Scan.unary.pair r
  have i := fst Scan.unary r
  have p := snd Scan.unary (vec.pair (unary.pair vec))
  have u := (fst vs t).comp p
  have y := (snd vs (unary.pair vec)).comp p
  have j := (fst Scan.unary vs).comp y
  have x := (snd Scan.unary vec).comp y
  have q := Fraction.divide.comp ((fetch s Scan.rat 0 j u).pair (fetch s Scan.rat 0 j x) s)
  have prod := Fraction.times.comp (q.pair (fetch s Scan.rat 0 i x) s)
  have rest := Fraction.minus.comp ((fetch s Scan.rat 0 i u).pair prod s)
  have correction := Fast.ite s (unaryEq.comp (i.pair j s)) q (const s rat 0)
  have step := Fraction.plus.comp (rest.pair correction s)
  refine (generate r Scan.rat ((length Scan.rat).comp (fst vs t)) step).congr ?_
  intro p; simp only [update,decide_eq_true_eq]

theorem exchange_fast : Fast (mat.pair (unary.pair vec)) mat
    (fun p => exchange p.1 p.2.1 p.2.2) :=
  mapWith vs (Scan.unary.pair vs) vs update_fast

variable {b : ℕ} {L : Type}

theorem solve_eq (t : Table b L) (v : Row b) :
    solve (rows t.dual) (List.ofFn v) = List.ofFn (t.solve v) := by
  rw [solve,List.length_ofFn]
  erw [transpose_rows (fun i => t.dual i),applyMat,rows,List.map_ofFn,
    Table.solve,BlockTrain.Net.tabulate_eq]
  apply congrArg List.ofFn
  funext i
  simp [dot_ofFn,mix_apply,mul_comm]

theorem select_eq (x : Row b) :
    select (List.ofFn x) = ((pick x).map (fun j => j.val+1)).getD 0 := by
  have hd (l : List ℕ) : l.headD 0 = l.head?.getD 0 := by cases l <;> rfl
  rw [select,hd,List.head?_map,List.head?_filter,List.length_ofFn,indices,
    List.ofFn_eq_map (f := fun i : Fin b => i.val),List.find?_map,Option.map_map]
  have eq : (fun j : Fin b => decide (2 < |(List.ofFn x)[j.val]?.getD 0|)) =
      fun j => decide (2 < |x j|) := funext fun j => by rw [lookup_eq]
  simp only [Function.comp_def,eq,pick]

theorem update_eq (u x : Row b) (j : Fin b) :
    update (List.ofFn u) j.val (List.ofFn x) = List.ofFn (pivot x j u) := by
  rw [update]
  rw [List.length_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [lookup_eq,Fin.val_inj,pivot]

theorem exchange_eq (t : Table b L) (v : Row b) (j : Fin b) (z : L) :
    exchange (rows t.dual) j.val (List.ofFn (t.solve v)) =
      rows (t.replace v j z).dual := by
  simp only [exchange,rows,List.map_ofFn,Function.comp_def,update_eq,
    Table.replace,BlockTrain.Net.tabulate_eq]
  rfl

end ThreeBody.BlockLearn.Binary.Dictionary
