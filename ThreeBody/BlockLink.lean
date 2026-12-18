module
public import ThreeBody.BlockDecode

/-! TB-70. Link a prefix subroutine into the TM2 scheduler. The result
tag is consumed; rejection restores the counter and acceptance halts. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Turing Wire Polynomial BlockCheck

namespace Link

def initial (s : Tape) (i : ℕ) : Bank := ⟨s,[],[],[],[],List.replicate i true⟩

def final (out : Tape) : Bank := ⟨out,[true],[],[],[],[]⟩

def gather := dispatch .idx Option.isSome (fun v => if v.isSome then push .src true else skip)
def scatter := loop .src (push .idx true)

theorem gather_run (s : Tape) (i : ℕ) :
    gather.Runs (initial s i) (initial (List.replicate i true ++ s) 0) (2*i+2) := by
  induction i generalizing s with
  | zero => exact Code.exit (v := none) (n := 1) rfl rfl (idle _)
  | succ i ih =>
    rw [List.replicate_succ',List.append_assoc,show 2*(i+1)+2 = 1+1+(2*i+2) by omega]
    refine repeatStep (v := some true) (by simp [initial,Bank.get,List.replicate_succ])
      (by rfl) ?_ (ih (true::s))
    simp only [initial,Bank.get,List.replicate_succ,List.tail_cons]
    exact write .src true _

theorem scatter_run (s : Tape) (i j : ℕ) :
    scatter.Runs (initial (unary.put i ++ s) j) (initial s (i+j)) (2*i+2) := by
  induction i generalizing j with
  | zero => rw [zero_add]; exact done _ (x' := s) rfl
  | succ i ih =>
    rw [show unary.put (i+1) = true::unary.put i by simp [unary,List.replicate_succ],
      show 2*(i+1)+2 = 1+1+(2*i+2) by omega,show i+1+j = i+(j+1) by omega]
    refine Code.next (x' := unary.put i ++ s) (by rfl) ?_ (ih (j+1))
    simp only [initial,List.replicate_succ]
    exact write .idx true _

def wrap (a : Code) :=
  (((push .src false).seq gather).seq a).seq
    (pop .src fun b => if b then push .aux true else scatter)

def packet (s : Tape) (i : ℕ) : Option Tape → Tape
  | none => false::(unary.put i ++ s)
  | some out => true::out

def finish (s : Tape) (i : ℕ) : Option Tape → Bank
  | none => initial s i
  | some out => final out

theorem wrap_run {a : Code} {s : Tape} {i m : ℕ} {out : Option Tape}
    (h : Acts a (unary.put i ++ s) (packet s i out) m) :
    (wrap a).Runs (initial s i) (finish s i out) (1+(2*i+2)+m+(1+(2*i+2))) := by
  have g := gather_run (false::s) i
  rw [show List.replicate i true ++ false::s = unary.put i ++ s by simp [unary]] at g
  have k := h ⟨[],[],[],[]⟩ [] []
  rw [List.append_nil,List.append_nil] at k
  refine Runs.seq (((write .src false (initial s i)).seq g).seq k) ?_
  cases out with
  | none =>
    have r := scatter_run s i 0
    exact Code.read (b := false) (x' := unary.put i ++ s) rfl r
  | some out =>
    exact Code.read (b := true) (x' := out) rfl ((write .aux true _).mono (by omega))

def engine (a : Code) : Engine where
  K := Reg
  input := .src
  output := .src
  counter := .idx
  sep := by decide
  L := Option a.L
  start := some a.start
  V := Option Bool
  reset := none
  body
    | some l => a.emit (fun j => some (some j)) (some none) l
    | none => .pop .aux (fun _ b => b) (.branch Option.isSome
        (.load (fun _ => none) .halt) (.goto fun _ => none))

variable (a : Code)

def ret (s : Tape) (i : ℕ) : Option Tape → (engine a).machine.Cfg
  | none => (engine a).frame s i none
  | some out => haltList (engine a).machine out

theorem start_eq (s : Tape) (i : ℕ) :
    (engine a).frame s i (some (engine a).start) =
      cfg (J := Option (Option a.L)) (some (some a.start)) (initial s i) := by
  simp only [Engine.frame,engine,cfg]
  congr 1
  funext k; cases k <;> rfl

theorem ret_eq (s : Tape) (i : ℕ) (out : Option Tape) :
    (engine a).machine.step (cfg (J := Option (Option a.L)) (some none) (finish s i out)) =
      some (ret a s i out) := by
  cases out <;> simp only [Engine.machine,FinTM2.step,cfg,engine,TM2.step,TM2.stepAux,
    finish,initial,final,Bank.get,ret,Engine.frame,haltList,List.head?_nil,List.head?_cons,
    Option.isSome_none,Option.isSome_some,Bool.cond_true,Bool.cond_false] <;>
    congr 2 <;> funext k <;> cases k <;> rfl

theorem link {s : Tape} {i m : ℕ} {out : Option Tape}
    (h : a.Runs (initial s i) (finish s i out) m) :
    (engine a).Steps ((engine a).frame s i (some (engine a).start)) (ret a s i out) (1+m) := by
  rw [start_eq]
  have run := h (Option (Option a.L)) (engine a).machine.m
    (fun j => some (some j)) (some none) (fun _ => rfl)
  exact Engine.Steps.trans (e := engine a) run ⟨⟨⟨1,ret_eq a s i out⟩,le_rfl⟩⟩

end Link
end ThreeBody.BlockLearn.Binary
