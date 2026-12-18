module
public import ThreeBody.BlockFixed

/-! TB-70. Variable-length tables. Move a variable-size element
across the length field without disturbing the following words. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire Polynomial
variable {α β γ : Type} {w : Wire α} {v : Wire β} {z : Wire γ}

theorem Wire.cons_len (w : Wire α) (a : α) (l : List α) :
    w.list.len (a::l) = 1+w.len a+w.list.len l := by
  simp only [list_len,List.length_cons,List.map_cons,List.sum_cons]; omega

theorem Wire.count_le (w : Wire α) (l : List α) : l.length ≤ w.list.len l := by
  rw [list_len]; omega

theorem Wire.member {a : α} {l : List α} (w : Wire α) (h : a ∈ l) :
    w.len a ≤ w.list.len l := by
  rw [list_len]
  exact (List.le_sum_of_mem (List.mem_map_of_mem h (f := w.len))).trans (Nat.le_add_left ..)

theorem Wire.bound_list {l : List α} {k : ℕ} (w : Wire α)
    (h : ∀ a ∈ l, w.len a ≤ k) : w.list.len l ≤ l.length+1+l.length*k := by
  rw [list_len]
  apply Nat.add_le_add_left
  simpa only [List.length_map,smul_eq_mul] using
    List.sum_le_length_nsmul (l.map w.len) k (by
      intro u hu; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu; exact h a ha)

namespace Fast
open Sink

theorem length (s : Scan w) : Fast w.list unary List.length :=
  prefixField s.list Scan.unary fun l => ⟨_,list_put w l⟩

def peel (a : Code) :=
  (((push .num false).seq discard.header).seq ((push .tmp false).seq a)).seq
    (putCount.seq restore)

theorem peel_run {a : Code} {k : ℕ} {b : Tape} (h : save.Takes a b k) (l : ℕ) (u : Tape) :
    Acts (peel a) (unary.put l ++ (b++u)) (b++(unary.put l ++ u))
      (1+(6*l+5)+(1+k)+(1+(2*l+2)+(3*b.length+2))) := by
  intro s x n
  simp only [List.append_assoc]
  have t := discard.headRun l s (b++(u++x)) (false::n)
  rw [dropBits,show List.replicate l true ++ false::n = unary.put l ++ n by simp [unary]] at t
  have g := h {s with tmp := false::s.tmp} (u++x) (unary.put l ++ n)
  rw [savedBits] at g
  exact (((write .num false (s.bank _ n)).seq t).seq
    ((write .tmp false (s.bank _ _)).seq g)).seq
    ((count_run l (park s b) (u++x) n).seq (recover s b _ _))

theorem uncons (s : Scan w) (d : α) :
    Fast w.list (w.pair w.list) (fun l => (l.headD d,l.tail)) := by
  obtain ⟨a,c,h⟩ := s save
  let b := w.put d ++ unary.put 0
  refine ⟨pop .src (fun r => if r then peel a else literal b),
    C c*(X+1)+11*X+16+C b.length,fun l => ?_⟩
  simp only [pair_len,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  cases l with
  | nil =>
    have e : w.len d + w.list.len [] = b.length := by
      rw [show b = w.put d ++ w.list.put [] from rfl,List.length_append]; rfl
    refine ⟨by rw [List.headD_nil,List.tail_nil,e]; omega,fun s x n => ?_⟩
    exact Runs.mono (n := 1+(1+b.length))
      (Code.read (b := false) (x' := x) rfl (literal_run b s x n)) (by omega)
  | cons a l =>
    rw [cons_len,List.headD_cons,List.tail_cons]
    refine ⟨by omega,fun s x n => ?_⟩
    have g := peel_run (h a) l.length (l.flatMap w.put) s x n
    change Runs _ _ (s.bank ((w.put a ++ w.list.put l) ++ x) n) _
    rw [list_put,list_put,List.flatMap_cons,List.length_cons,unary_succ,List.cons_append]
    refine (Code.read (b := true) (x' := _ ++ x) rfl g).mono ?_
    have := count_le w l
    have := Nat.mul_le_mul_left c (show w.len a+1 ≤ 1+w.len a+w.list.len l+1 by omega)
    change 1+(1+_+_+(_+(3*w.len a+2))) ≤ _
    omega

theorem head (s : Scan w) (d : α) : Fast w.list w (fun l => l.headD d) :=
  (fst s s.list).comp (uncons s d)

theorem tail (s : Scan w) [Inhabited α] : Fast w.list w.list List.tail :=
  ((snd s w.list).comp (uncons s default)).congr fun _ => rfl

theorem tail_le (w : Wire α) (l : List α) : w.list.len l.tail ≤ w.list.len l := by
  cases l with
  | nil => exact le_rfl
  | cons a l => rw [cons_len,List.tail_cons]; omega

theorem drop (s : Scan w) [Inhabited α] :
    Fast (unary.pair w.list) w.list (fun x => x.2.drop x.1) := by
  refine iterate (N := Prod.fst) (fun x : ℕ × List α => fun i => x.2.drop i)
    (by simpa using identity (unary.pair w.list)) (tail s) ?_ X ?_
  · intro x i _; simp [List.tail_drop]
  · intro x i _
    rw [eval_X,pair_len]
    refine le_trans ?_ (Nat.le_add_left ..)
    induction i with
    | zero => simp
    | succ i ih => rw [← List.tail_drop]; exact (tail_le _ _).trans (ih (by omega))

theorem lookup (s : Scan w) (d : α) :
    Fast (unary.pair w.list) w (fun x => x.2[x.1]?.getD d) := by
  let _ : Inhabited α := ⟨d⟩
  refine ((head s d).comp (drop s)).congr fun x => ?_
  rw [← List.head?_drop]; cases x.2.drop x.1 <;> rfl

end Fast
end ThreeBody.BlockLearn.Binary
