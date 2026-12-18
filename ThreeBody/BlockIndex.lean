module
public import ThreeBody.BlockContract

/-! TB-70. Enumerate variable finite types in wire order. Only
positions in explicit tables are unary; a cell address stays binary. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Polynomial
namespace Fast

def indices (n : ℕ) := List.ofFn (fun i : Fin n => i.val)

theorem enumerate : Fast unary unary.list indices := by
  have step := (cons Scan.unary).comp
    ((const Scan.unary.list unary 0).pair (mapList Scan.unary Scan.unary succ) Scan.unary.list)
  refine recur Scan.unary (identity unary) pred (const Scan.unary unary.list [])
    (step.comp (fst Scan.unary.list Scan.unary)) ?_ ?_ ?_ (X+X*X) ?_
  · intro n h; simp only [unary_len,Nat.pred_eq_sub_one]; omega
  · intro n h; subst n; simp [indices]
  · rintro (_|n) h
    · contradiction
    · change 0::(indices n).map Nat.succ = indices (n+1)
      rw [indices,indices,List.ofFn_succ,List.map_ofFn]; rfl
  · intro n
    rw [eval_add,eval_mul,eval_X,unary_len]
    refine (bound_list unary (k := n+1) ?_).trans ?_
    · intro i hi
      obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hi
      rw [unary_len]; exact Nat.succ_le_succ j.isLt.le
    · rw [indices,List.length_ofFn]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _))

variable {α β : Type} {w : Wire α} {v : Wire β}

theorem generate (s : Scan w) (t : Scan v) {f : ℕ × α → β} {n : α → ℕ}
    (size : Fast w unary n) (h : Fast (unary.pair w) v f) :
    Fast w v.list (fun x => List.ofFn (fun i : Fin (n x) => f (i.val,x))) := by
  refine ((mapWith Scan.unary s t h).comp
    ((enumerate.comp size).pair (identity w) s)).congr ?_
  intro x; rw [indices,List.map_ofFn]; rfl

theorem fetch (s : Scan w) (t : Scan v) (d : β) {n : α → ℕ} {l : α → List β}
    (i : Fast w unary n) (a : Fast w v.list l) :
    Fast w v (fun x => (l x)[n x]?.getD d) := (lookup t d).comp (i.pair a s)

theorem lookup_eq {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD d = f i := by simp [i.isLt]

theorem address : Fast (unary.pair nat) bit (fun p => p.2.bits[p.1]?.getD false) :=
  (lookup Scan.bit false).comp (bits.right Scan.unary)

theorem binary_val {n : ℕ} (j : ℕ) (i : Fin n) :
    (BlockTrain.binary n j i).val = (j.bits[i.val]?.getD false).toNat := by
  induction n generalizing j with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [BlockTrain.binary,Fin.cons_zero]
      change j%2 = (j.bits[0]?.getD false).toNat
      rw [Nat.mod_two_of_bodd,Nat.bodd_eq_bits_head]
      cases j.bits <;> rfl
    | succ i =>
      rw [BlockTrain.binary,Fin.cons_succ,← Nat.div2_val,ih,Nat.div2_bits_eq_tail,
        List.getElem?_tail]; rfl

end Fast

namespace Dense
open Fast

def transpose (p : ℕ × Mat) : Mat :=
  List.ofFn fun i : Fin p.1 => p.2.map (fun r => r[i.val]?.getD 0)

theorem transpose_fast : Fast (unary.pair mat) mat transpose := by
  have element := fetch (vs.pair Scan.unary) Scan.rat 0 (snd vs unary) (fst vs Scan.unary)
  have column := mapWith vs Scan.unary Scan.rat element
  have t := Scan.unary.pair ms
  have s := Scan.unary.pair t
  have i := fst Scan.unary t
  have a := (snd Scan.unary mat).comp (snd Scan.unary (unary.pair mat))
  exact (generate t vs (fst Scan.unary ms) (column.comp (a.pair i s))).congr fun _ => rfl

def rows {w : ℕ} (A : Fin w → Fin w → ℚ) : Mat :=
  List.ofFn fun i => List.ofFn (A i)

theorem transpose_rows {w : ℕ} (A : Fin w → Fin w → ℚ) :
    transpose (w,rows A) = rows (fun i j => A j i) := by
  unfold transpose rows
  apply congrArg List.ofFn
  funext i
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => lookup_eq (A j) _ i)

end Dense
end ThreeBody.BlockLearn.Binary
