module
public import ThreeBody.BlockScan

/-! TB-70. Save, discard, restore and duplicate a self-delimiting prefix.
Two pairs of stacks hold reversed data and matching tally marks. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire

namespace Sink

def discard : Sink where
  act _ := skip
  put s _ := s
  step _ _ _ _ := (idle _).mono (by decide)

def save : Sink where
  act b := (push .aux b).seq (push .tmp true)
  put s b := {s with aux := b::s.aux, tmp := true::s.tmp}
  step b _ _ _ := ((write .aux b _).seq (write .tmp true _)).mono (by decide)

def twice : Sink where
  act b := (save.act b).seq ((push .saved b).seq (push .idx true))
  put s b := ⟨b::s.aux,true::s.tmp,b::s.saved,true::s.idx⟩
  step b _ _ _ := ((write .aux b _).seq (write .tmp true _)).seq
    ((write .saved b _).seq (write .idx true _))

theorem dropBits (s : Rest) (w : Tape) : discard.send s w = s := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

def park (s : Rest) (w : Tape) : Rest :=
  {s with aux := w.reverse ++ s.aux, tmp := unary.put w.length ++ s.tmp}

def park₂ (s : Rest) (w : Tape) : Rest :=
  {s with saved := w.reverse ++ s.saved, idx := unary.put w.length ++ s.idx}

theorem savedBits (s : Rest) (w : Tape) :
    save.send {s with tmp := false::s.tmp} w = park s w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [append,ih]
    simp [park,send,save,unary,List.replicate_succ]

theorem copiedBits (s : Rest) (w : Tape) :
    twice.send {s with tmp := false::s.tmp,idx := false::s.idx} w = park (park₂ s w) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [append,ih]
    simp [park,park₂,send,twice,unary,List.replicate_succ]

def restore := loop .tmp (pop .aux (push .src))
def restore₂ := loop .idx (pop .saved (push .src))

theorem recover (s : Rest) (w x n : Tape) :
    restore.Runs ((park s w).bank x n) (s.bank (w++x) n) (3*w.length+2) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact done _ (x' := s.tmp) rfl
  | append_singleton w b ih =>
    have ep : park s (w++[b]) =
        {park s w with aux := b::(park s w).aux, tmp := true::(park s w).tmp} := by
      simp [park,unary,List.replicate_succ]
    rw [ep,List.append_assoc,List.length_append,List.length_singleton,
      show 3*(w.length+1)+2 = 1+(1+1)+(3*w.length+2) by omega]
    refine Code.next (x' := (park s w).tmp) (by rfl) ?_ (ih (b::x))
    exact Code.read (b := b) (x' := (park s w).aux) rfl (write .src b _)

theorem recover₂ (s : Rest) (w x n : Tape) :
    restore₂.Runs ((park₂ s w).bank x n) (s.bank (w++x) n) (3*w.length+2) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact done _ (x' := s.idx) rfl
  | append_singleton w b ih =>
    have ep : park₂ s (w++[b]) =
        {park₂ s w with saved := b::(park₂ s w).saved, idx := true::(park₂ s w).idx} := by
      simp [park₂,unary,List.replicate_succ]
    rw [ep,List.append_assoc,List.length_append,List.length_singleton,
      show 3*(w.length+1)+2 = 1+(1+1)+(3*w.length+2) by omega]
    refine Code.next (x' := (park₂ s w).idx) (by rfl) ?_ (ih (b::x))
    exact Code.read (b := b) (x' := (park₂ s w).saved) rfl (write .src b _)

end Sink

def Acts (a : Code) (u v : Tape) (k : ℕ) :=
  ∀ (s : Rest) x n, a.Runs (s.bank (u++x) n) (s.bank (v++x) n) k

namespace Acts
variable {a b : Code} {u v w : Tape} {k l : ℕ}

theorem mono (h : Acts a u v k) (le : k ≤ l) : Acts a u v l :=
  fun s x n => (h s x n).mono le

theorem seq (h : Acts a u v k) (g : Acts b v w l) :
    Acts (a.seq b) u w (k+l) := fun s x n => (h s x n).seq (g s x n)

theorem tail (h : Acts a u v k) (w : Tape) : Acts a (u++w) (v++w) k := by
  intro s x n
  rw [List.append_assoc,List.append_assoc]
  exact h _ _ _

open Sink

theorem drop (h : discard.Takes a w k) : Acts a w [] k := by
  intro s x n
  have g := h s x n
  rw [dropBits] at g
  exact g

theorem under (p : save.Takes a w k) (h : Acts b u v l) :
    Acts (((push .tmp false).seq a).seq (b.seq restore)) (w++u) (w++v)
      (1+k+(l+(3*w.length+2))) := by
  intro s x n
  rw [List.append_assoc,List.append_assoc]
  have g := p {s with tmp := false::s.tmp} (u++x) n
  rw [savedBits] at g
  exact ((write .tmp false (s.bank _ n)).seq g).seq
    ((h (park s w) x n).seq (recover s w (v++x) n))

theorem copy (p : twice.Takes a w k) :
    Acts ((((push .tmp false).seq (push .idx false)).seq a).seq (restore.seq restore₂))
      w (w++w) (2+k+(3*w.length+2+(3*w.length+2))) := by
  intro s x n
  rw [List.append_assoc]
  have g := p {s with tmp := false::s.tmp,idx := false::s.idx} x n
  rw [copiedBits] at g
  exact (((write .tmp false (s.bank _ n)).seq (write .idx false _)).seq g).seq
    ((recover (park₂ s w) w x n).seq (recover₂ s w (w++x) n))

end Acts
end ThreeBody.BlockLearn.Binary
