module
public import ThreeBody.BlockLoop

/-! TB-70. Traversal and construction of variable-length wire lists.
`Wire.bit.list` in particular is the representation of a binary magnitude. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire Polynomial
variable {α : Type} {w : Wire α}

theorem Wire.list_put (w : Wire α) (l : List α) :
    w.list.put l = unary.put l.length ++ l.flatMap w.put := by
  have tab (l : List α) : (w.table l.length).put l.get = l.flatMap w.put := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.flatMap_cons,← ih]
      rfl
  exact congrArg (unary.put l.length ++ ·) (tab l)

theorem Wire.unary_succ (n : ℕ) : unary.put (n+1) = true::unary.put n := by
  simp [unary,List.replicate_succ]

theorem Sink.items {d : Sink} {a : Code} {c : ℕ}
    (h : ∀ x, d.Takes a (w.put x) (c*(w.len x+1))) (l : List α)
    (s : Rest) (x n : Tape) :
    (loop .num a).Runs (s.bank (l.flatMap w.put ++ x) (unary.put l.length ++ n))
      ((d.send s (l.flatMap w.put)).bank x n)
      (l.length+c*((l.map w.len).sum+l.length)+2) := by
  induction l generalizing s with
  | nil => simp only [List.length_nil,List.map_nil,List.sum_nil,zero_add,mul_zero]
           exact done _ (x' := n) rfl
  | cons b l ih =>
    rw [List.length_cons,unary_succ,List.flatMap_cons,List.append_assoc,d.append,
      List.map_cons,List.sum_cons]
    have e : l.length+1+c*(w.len b+(l.map w.len).sum+(l.length+1))+2 =
        1+c*(w.len b+1)+(l.length+c*((l.map w.len).sum+l.length)+2) := by
      simp only [mul_add]; omega
    rw [e]
    exact Code.next (x' := unary.put l.length ++ n) rfl (h b s _ _) (ih _)

theorem Scan.list (s : Scan w) : Scan w.list := by
  intro d
  obtain ⟨a,c,h⟩ := s d
  refine ⟨d.counted a,c+8,fun l => ?_⟩
  rw [list_put,list_len]
  refine (d.countedRun _ _ (Sink.items h l)).mono ?_
  simp only [add_mul,mul_add]
  omega

namespace Fast

def putCount := (push .src false).seq (loop .num (push .src true))

theorem count_run (k : ℕ) (s : Rest) (x n : Tape) :
    putCount.Runs (s.bank x (unary.put k ++ n)) (s.bank (unary.put k ++ x) n) (1+(2*k+2)) := by
  have h (y : Tape) : (loop .num (push .src true)).Runs (s.bank y (unary.put k ++ n))
      (s.bank (List.replicate k true ++ y) n) (2*k+2) := by
    induction k generalizing y with
    | zero => exact done _ (x' := n) rfl
    | succ k ih =>
      rw [unary_succ,List.replicate_succ',List.append_assoc,
        show 2*(k+1)+2 = 1+1+(2*k+2) by omega]
      exact Code.next (x' := unary.put k ++ n) rfl (write .src true _) (ih (true::y))
  rw [show unary.put k ++ x = List.replicate k true ++ false::x by simp [unary]]
  exact (write .src false _).seq (h _)

open Sink

def consCode (a : Code) :=
  ((push .tmp false).seq a).seq (((push .num false).seq discard.header).seq
    (restore.seq (putCount.seq (push .src true))))

theorem cons_run {a : Code} {k : ℕ} {b : Tape} (h : save.Takes a b k) (l : ℕ) (u : Tape) :
    Acts (consCode a) (b++(unary.put l ++ u)) (unary.put (l+1) ++ (b++u))
      (1+k+(1+(6*l+5)+(3*b.length+2+(1+(2*l+2)+1)))) := by
  intro s x n
  rw [List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc,unary_succ]
  have g := h {s with tmp := false::s.tmp} (unary.put l ++ (u++x)) n
  rw [savedBits] at g
  have t := discard.headRun l (park s b) (u++x) (false::n)
  rw [dropBits,show List.replicate l true ++ false::n = unary.put l ++ n by simp [unary]] at t
  exact ((write .tmp false (s.bank _ n)).seq g).seq
    (((write .num false ((park s b).bank _ n)).seq t).seq
      ((recover s b _ _).seq ((count_run l s (b++(u++x)) n).seq (write .src true _))))

theorem cons (s : Scan w) :
    Fast (w.pair w.list) w.list (fun x => x.1::x.2) := by
  obtain ⟨a,c,h⟩ := s save
  refine ⟨consCode a,C c*(X+1)+8*X+14,fun ⟨b,l⟩ => ?_⟩
  simp only [pair_len,list_len,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat,
    List.length_cons,List.map_cons,List.sum_cons]
  refine ⟨by omega,?_⟩
  change Acts _ (w.put b ++ w.list.put l) (w.list.put (b::l)) _
  rw [list_put,list_put,List.flatMap_cons,List.length_cons]
  have := Nat.mul_le_mul_left c (show w.len b+1 ≤ w.len b+
    (l.length+1+(l.map w.len).sum)+1 by omega)
  refine (cons_run (h b) l.length _).mono ?_
  unfold len at *
  omega

end Fast
end ThreeBody.BlockLearn.Binary
