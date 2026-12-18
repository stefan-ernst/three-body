module
public import ThreeBody.BlockCounted

/-! TB-70. A finite dispatcher for a binary recursion with data
dependence between children. The number of calls is a proof bound,
not a loop counter supplied to the program. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire

inductive Flow (a b c : Code) (m : ℕ) : Tape → Tape → ℕ → Prop
  | stop {u v} : Acts a u (false::v) m → Flow a b c m u v 1
  | fork {u l x r y v f g i j} :
      Acts a u (true::(l++f)) m → Flow a b c m l x i →
      Acts b (x++f) (r++g) m → Flow a b c m r y j →
      Acts c (y++g) v m → Flow a b c m u v (i+j+1)

namespace Flow
def stack : Tape → Code
  | [] => skip
  | b::l => (stack l).seq (push .num b)

theorem stacked (l : Tape) (s : Rest) (u t : Tape) :
    (stack l).Runs (s.bank u t) (s.bank u (l++t)) (1+l.length) := by
  induction l with
  | nil => exact idle _
  | cons b l ih =>
    rw [List.length_cons,← add_assoc]
    exact ih.seq (write .num b _)

def call : Tape := [true,true]
def mid : Tape := [true,false,true]
def join : Tape := [true,false,false]
def schedule := call ++ mid ++ call ++ join
def enter (a : Code) := a.seq (pop .src fun v => if v then stack schedule else skip)
def body (a b c : Code) :=
  pop .num fun v => if v then enter a else pop .num fun w => if w then b else c
def program (a b c : Code) := (stack (call++[false])).seq (loop .num (body a b c))

variable {a b c : Code} {m n : ℕ} {u v : Tape}
theorem invoke (e : Bool) (h : Acts a u (e::v) m) (b c : Code) (s : Rest) (x t : Tape) :
    (body a b c).Runs (s.bank (u++x) (true::t))
      (s.bank (v++x) ((if e then schedule else []) ++ t)) (m+13) := by
  cases e
  · refine Runs.mono (n := 1+(m+(1+1))) ?_ (by omega)
    apply Code.read (b := true) (x' := t) rfl
    exact (h s x t).seq (Code.read (b := false) (x' := v++x) rfl (idle _))
  · refine Runs.mono (n := 1+(m+(1+(1+schedule.length)))) ?_
      (by rw [show schedule.length = 10 from rfl]; omega)
    apply Code.read (b := true) (x' := t) rfl
    exact (h s x t).seq (Code.read (b := true) (x' := v++x) rfl (stacked _ _ _ _))

theorem resume (e : Bool) (h : Acts (if e then b else c) u v m) (a : Code)
    (s : Rest) (x t : Tape) :
    (body a b c).Runs (s.bank (u++x) (false::e::t)) (s.bank (v++x) t) (1+(1+m)) := by
  apply Code.read (b := false) (x' := e::t) rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  apply Code.read (b := e) (x' := t) rfl
  exact h s x t

theorem tick {s : Rest} {x t : Tape} {y z : Bank} {k : ℕ}
    (step : a.Runs (s.bank x t) y m) (cont : (loop .num a).Runs y z k) :
    (loop .num a).Runs (s.bank x (true::t)) z (1+m+k) := Code.next (x' := t) rfl step cont

theorem run (h : Flow a b c m u v n) (s : Rest) (x t : Tape) {y : Bank} {k : ℕ}
    (cont : (loop .num (body a b c)).Runs (s.bank (v++x) t) y k) :
    (loop .num (body a b c)).Runs (s.bank (u++x) (call++t)) y (n*(3*m+20)+k) := by
  induction h generalizing x t k with
  | stop h =>
    refine (tick (invoke false h b c s x t) cont).mono ?_
    rw [one_mul]; omega
  | @fork u l p r q v f g i j down _ between _ back ihl ihr =>
    have last := tick (resume (b := b) (c := c) false back a s x t) cont
    rw [List.append_assoc] at last
    have right := ihr (g++x) (join++t) last
    rw [← List.append_assoc r] at right
    have next := tick (resume (b := b) (c := c) true between a s x (call++(join++t))) right
    rw [List.append_assoc] at next
    have left := ihl (f++x) (mid++(call++(join++t))) next
    rw [← List.append_assoc l] at left
    refine (tick (invoke true down b c s x t) left).mono ?_
    rw [Nat.succ_mul (i+j),add_mul i j]; omega

theorem execute (h : Flow a b c m u v n) : Acts (program a b c) u v (4+(n*(3*m+20)+2)) := by
  intro s x t
  exact (stacked (call++[false]) s (u++x) t).seq
    (h.run s x (false::t) (done _ (x' := t) rfl))
end Flow
end ThreeBody.BlockLearn.Binary
