module
public import ThreeBody.BlockDyadic

/-! TB-70. Costed recursion by descent and ascent. Save each argument
as a suffix of the source, and unwind with the returned value on top.
Only the depth is represented in unary. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire Polynomial

inductive Chain (a : Code) (m : ℕ) : Tape → Tape → ℕ → Prop
  | nil (u) : Chain a m u u 0
  | cons {u v w n} : Acts a u v m → Chain a m v w n → Chain a m u w (n+1)

namespace Chain
variable {a : Code} {m n : ℕ} {u v w : Tape}

theorem tail (h : Chain a m u v n) (z : Tape) : Chain a m (u++z) (v++z) n := by
  induction h with
  | nil => exact .nil _
  | cons g _ ih => exact .cons (g.tail z) ih

theorem snoc (h : Chain a m u v n) (g : Acts a v w m) : Chain a m u w (n+1) := by
  induction h with
  | nil => exact .cons g (.nil _)
  | cons k _ ih => exact .cons k (ih g)

theorem run (h : Chain a m u v n) (s : Rest) (x t : Tape) :
    (loop .num a).Runs (s.bank (u++x) (unary.put n ++ t)) (s.bank (v++x) t)
      (n*(1+m)+2) := by
  induction h with
  | nil => rw [zero_mul,zero_add]; exact done _ (x' := t) rfl
  | @cons u v w n g _ ih =>
    rw [unary_succ,Nat.succ_mul,add_comm (n*_),(add_assoc (1+m))]
    exact Code.next (x' := unary.put n ++ t) rfl (g s x _) ih

theorem counted (h : Chain a m u v n) :
    Acts (Sink.discard.counted a) (unary.put n ++ u) v (1+(6*n+5)+(n*(1+m)+2)) := by
  intro s x t
  rw [List.append_assoc]
  have g := Sink.discard.headRun n s (u++x) (false::t)
  rw [Sink.dropBits] at g
  have r := h.run s x t
  rw [show unary.put n ++ t = List.replicate n true ++ false::t by simp [unary]] at r
  exact ((write .num false (s.bank _ t)).seq g).seq r

def program (a b c : Code) :=
  ((push .num false).seq Sink.discard.header).seq
    (((Sink.discard.counted a).seq b).seq (loop .num c))

theorem execute {b c : Code} {z : Tape} (d : Chain a m u v n)
    (base : Acts b v w m) (r : Chain c m w z n) :
    Acts (program a b c) (unary.put n ++ (unary.put n ++ u)) z
      (1+(6*n+5)+(1+(6*n+5)+(n*(1+m)+2)+m+(n*(1+m)+2))) := by
  intro s x t
  rw [List.append_assoc,List.append_assoc]
  have g := Sink.discard.headRun n s (unary.put n ++ (u++x)) (false::t)
  rw [Sink.dropBits,show List.replicate n true ++ false::t = unary.put n ++ t by
    simp [unary]] at g
  have e := (d.counted.seq base) s x (unary.put n ++ t)
  rw [List.append_assoc] at e
  exact ((write .num false (s.bank _ t)).seq g).seq (e.seq (r.run s x t))
end Chain

namespace Fast
variable {α β : Type} {w : Wire α} {v : Wire β} {N : α → ℕ} {f : α → β}
  {lower : α → α} {base : α → β} {up : β × α → β}

theorem trace {a b c : Code} (m l : ℕ)
    (down : ∀ x, w.len x ≤ l → Acts a (w.put x) (w.put (lower x) ++ w.put x) m)
    (stop : ∀ x, w.len x ≤ l → N x = 0 → Acts b (w.put x) (v.put (f x)) m)
    (back : ∀ x, w.len x ≤ l → N x ≠ 0 →
      Acts c (v.put (f (lower x)) ++ w.put x) (v.put (f x)) m)
    (shrink : ∀ x, N x ≠ 0 → w.len (lower x) ≤ w.len x ∧ N (lower x)+1 = N x)
    (x : α) (hx : w.len x ≤ l) :
    ∃ u z, Chain a m (w.put x) u (N x) ∧ Acts b u z m ∧ Chain c m z (v.put (f x)) (N x) := by
  by_cases h : N x = 0
  · rw [h]; exact ⟨_,_,.nil _,stop x hx h,.nil _⟩
  obtain ⟨small,e⟩ := shrink x h
  obtain ⟨u,z,d,b',r⟩ := trace m l down stop back shrink (lower x) (small.trans hx)
  rw [← e]
  exact ⟨_,_,.cons (down x hx) (d.tail _),b'.tail _,(r.tail _).snoc (back x hx h)⟩
termination_by N x
decreasing_by omega

/-- No recursive call is a primitive. `q` bounds the output on every
subproblem; its length is charged again at each return. -/
theorem recur (s : Scan w) (depth : Fast w unary N)
    (d : Fast w w lower) (b : Fast w v base) (r : Fast (v.pair w) v up)
    (shrink : ∀ x, N x ≠ 0 → w.len (lower x) ≤ w.len x ∧ N (lower x)+1 = N x)
    (zero : ∀ x, N x = 0 → base x = f x)
    (step : ∀ x, N x ≠ 0 → up (f (lower x),x) = f x)
    (q : ℕ[X]) (size : ∀ x, v.len (f x) ≤ q.eval (w.len x)) : Fast w v f := by
  obtain ⟨i,p,init⟩ := depth.pair (depth.pair (identity w) s) s
  obtain ⟨a,A,down⟩ := d.pair (identity w) s
  obtain ⟨b,B,stop⟩ := b
  obtain ⟨c,C,back⟩ := r
  let M := A+B+C.comp (q+X)
  refine ⟨i.seq (Chain.program a b c),p+(12*p+16+2*(p*(1+M))+M)+q,fun x => ?_⟩
  let l := w.len x
  let m := M.eval l
  have me : m = A.eval l+B.eval l+C.eval (q.eval l+l) := by
    simp only [m,M,eval_add,eval_comp,eval_X]
  have lo : ∀ y, w.len y ≤ l → Acts a (w.put y) (w.put (lower y) ++ w.put y) m := by
    intro y h
    exact (down y).2.mono ((Engine.monotone A h).trans (by rw [me]; omega))
  have z : ∀ y, w.len y ≤ l → N y = 0 → Acts b (w.put y) (v.put (f y)) m := by
    intro y h e
    rw [← zero y e]
    exact (stop y).2.mono ((Engine.monotone B h).trans (by rw [me]; omega))
  have hi : ∀ y, w.len y ≤ l → N y ≠ 0 →
      Acts c (v.put (f (lower y)) ++ w.put y) (v.put (f y)) m := by
    intro y h e
    have bound : (v.pair w).len (f (lower y),y) ≤ q.eval l+l := by
      rw [pair_len]
      exact Nat.add_le_add ((size _).trans (Engine.monotone q ((shrink y e).1.trans h))) h
    rw [← step y e]
    exact (back (f (lower y),y)).2.mono ((Engine.monotone C bound).trans (by rw [me]; omega))
  obtain ⟨_,_,d',b',r'⟩ := trace m l lo z hi shrink x le_rfl
  have n : N x ≤ p.eval l := by
    have := (init x).1
    rw [pair_len,unary_len] at this
    exact (Nat.le_succ _).trans ((Nat.le_add_right ..).trans this)
  simp only [eval_add,eval_mul,eval_one,eval_ofNat]
  refine ⟨(size x).trans (Nat.le_add_left ..),((init x).2.seq (d'.execute b' r')).mono ?_⟩
  have := Nat.mul_le_mul_right (1+m) n
  unfold m l at *
  omega

end Fast
end ThreeBody.BlockLearn.Binary
