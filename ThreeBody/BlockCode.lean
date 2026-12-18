module
public import ThreeBody.BlockMachine

/-! TB-70. Structured subroutines with finite labels. `Runs` already
counts Mathlib TM2 steps, including jumps and loop tests. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Turing StateTransition

inductive Reg where
  | src | aux | tmp | num | saved | idx
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.src,.aux,.tmp,.num,.saved,.idx},by intro k; cases k <;> simp⟩

structure Bank where
  src : Tape
  aux : Tape
  tmp : Tape
  num : Tape
  saved : Tape
  idx : Tape

def Bank.get (s : Bank) : Reg → Tape
  | .src => s.src
  | .aux => s.aux
  | .tmp => s.tmp
  | .num => s.num
  | .saved => s.saved
  | .idx => s.idx

def Bank.set (s : Bank) (k : Reg) (x : Tape) : Bank :=
  match k with
  | .src => {s with src := x}
  | .aux => {s with aux := x}
  | .tmp => {s with tmp := x}
  | .num => {s with num := x}
  | .saved => {s with saved := x}
  | .idx => {s with idx := x}

theorem Bank.update (s : Bank) (k : Reg) (x : Tape) :
    Function.update s.get k x = (s.set k x).get := by
  funext i; cases i <;> cases k <;> rfl

abbrev Instr (J : Type) := TM2.Stmt (fun _ : Reg => Bool) J (Option Bool)

structure Code where
  L : Type
  [finite : Fintype L]
  start : L
  emit : ∀ {J : Type}, (L → J) → J → L → Instr J

attribute [instance] Code.finite

namespace Code
variable {J : Type}

def cfg (j : J) (s : Bank) : TM2.Cfg (fun _ : Reg => Bool) J (Option Bool) :=
  ⟨some j,none,s.get⟩

def Path (m : J → Instr J) (x : J) (s : Bank) (y : J) (t : Bank) (n : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step m) (cfg x s) (some (cfg y t)) n)

variable {s t u : Bank} {n r : ℕ} {m : J → Instr J} {x y z : J}

theorem Path.trans (a : Path m x s y t n) (b : Path m y t z u r) :
    Path m x s z u (n+r) := by
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ a.some b.some⟩

theorem Path.one (a : TM2.step m (cfg x s) = some (cfg y t)) :
    Path m x s y t 1 := ⟨⟨⟨1,a⟩,le_rfl⟩⟩

/-- Quantify over the surrounding program, including the return address.
The linking equation only constrains the subroutine's own labels. -/
def Runs (c : Code) (s t : Bank) (n : ℕ) :=
  ∀ (J : Type) (m : J → Instr J) (i : c.L → J) (out : J),
    (∀ l, m (i l) = c.emit i out l) → Path m (i c.start) s out t n

variable {a b : Code}

theorem Runs.mono (h : a.Runs s t n) (le : n ≤ r) : a.Runs s t r := by
  intro J m i out e
  obtain ⟨p⟩ := h J m i out e
  exact ⟨p.toEvalsTo,p.steps_le_m.trans le⟩

def skip : Code where
  L := Unit
  start := ()
  emit _ out _ := .goto fun _ => out

def push (k : Reg) (v : Bool) : Code where
  L := Unit
  start := ()
  emit _ out _ := .push k (fun _ => v) (.goto fun _ => out)

theorem idle (s : Bank) : skip.Runs s s 1 := by
  intro J m i out e
  apply Path.one
  rw [cfg,TM2.step,e]
  rfl

theorem write (k : Reg) (v : Bool) (s : Bank) :
    (push k v).Runs s (s.set k (v::s.get k)) 1 := by
  intro J m i out e
  apply Path.one
  rw [cfg,TM2.step,e]
  simp [cfg,push,Bank.update]

def seq (a b : Code) : Code where
  L := a.L ⊕ b.L
  start := .inl a.start
  emit i out := Sum.elim
    (a.emit (i ∘ Sum.inl) (i (.inr b.start)))
    (b.emit (i ∘ Sum.inr) out)

theorem Runs.seq (h : a.Runs s t n) (g : b.Runs t u r) :
    (a.seq b).Runs s u (n+r) := by
  intro J m i out e
  exact (h J m (i ∘ Sum.inl) (i (.inr b.start)) (fun l => e (.inl l))).trans
    (g J m (i ∘ Sum.inr) out (fun l => e (.inr l)))

/-- Each branch either returns or jumps back to the pop instruction.
The branch decision uses only the symbol, even for the empty stack. -/
abbrev dispatch (k : Reg) (again : Option Bool → Bool) (f : Option Bool → Code) : Code where
  L := Option (Σ v, (f v).L)
  start := none
  emit i out
    | none =>
      let jump := fun v => TM2.Stmt.load (fun _ => none)
        (.goto fun _ => i (some ⟨v,(f v).start⟩))
      .pop k (fun _ x => x)
        (.branch Option.isSome
          (.branch (fun x => x.getD false) (jump (some true)) (jump (some false)))
          (jump none))
    | some ⟨v,l⟩ => (f v).emit (fun j => i (some ⟨v,j⟩)) (if again v then i none else out) l

variable {k : Reg} {again : Option Bool → Bool} {f : Option Bool → Code}
  {v : Option Bool}

theorem branch (top : (s.get k).head? = v)
    (h : (f v).Runs (s.set k (s.get k).tail) t n)
    (i : (dispatch k again f).L → J) (out : J)
    (e : ∀ l, m (i l) = (dispatch k again f).emit i out l) :
    Path m (i none) s (if again v then i none else out) t (1+n) := by
  refine Path.trans (y := i (some ⟨v,(f v).start⟩)) ?_
    (h J m (fun j => i (some ⟨v,j⟩)) _ (fun l => e (some ⟨v,l⟩)))
  apply Path.one
  rw [cfg,TM2.step,e]
  cases v with
  | none => simp [top,cfg,Bank.update]
  | some b => cases b <;> simp [top,cfg,Bank.update]

theorem exit (top : (s.get k).head? = v) (stop : again v = false)
    (h : (f v).Runs (s.set k (s.get k).tail) t n) :
    (dispatch k again f).Runs s t (1+n) := by
  intro J m i out e
  simpa only [stop,Bool.false_eq_true,↓reduceIte] using branch top h i out e

theorem repeatStep (top : (s.get k).head? = v) (more : again v = true)
    (h : (f v).Runs (s.set k (s.get k).tail) t n)
    (g : (dispatch k again f).Runs t u r) :
    (dispatch k again f).Runs s u (1+n+r) := by
  intro J m i out e
  have p := branch top h i out e
  simp only [more,↓reduceIte] at p
  exact p.trans (g J m i out e)

def pop (k : Reg) (f : Bool → Code) :=
  dispatch k (fun _ => false) (fun v => f (v.getD false))

theorem read {b : Bool} {f : Bool → Code} (top : s.get k = b::x')
    (h : (f b).Runs (s.set k x') t n) : (pop k f).Runs s t (1+n) := by
  apply exit (v := some b) (by rw [top]; rfl) rfl
  rw [top]; exact h

/-- Consume a unary prefix. The terminating false is consumed too. -/
def loop (k : Reg) (c : Code) :=
  dispatch k (fun v => v.getD false) (fun v => if v.getD false then c else skip)

theorem done (a : Code) (top : s.get k = false::x') :
    (loop k a).Runs s (s.set k x') 2 := by
  apply exit (n := 1) (v := some false) (by rw [top]; rfl) rfl
  rw [top]; exact idle _

theorem next (top : s.get k = true::x') (h : a.Runs (s.set k x') t n)
    (g : (loop k a).Runs t u r) : (loop k a).Runs s u (1+n+r) := by
  refine repeatStep (v := some true) (by rw [top]; rfl) rfl ?_ g
  rw [top]; exact h

end Code
end ThreeBody.BlockLearn.Binary
