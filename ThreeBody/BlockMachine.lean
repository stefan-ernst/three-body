module
public import ThreeBody.BlockWireSize

/-! TB-70. Mathlib TM2 scheduler. All stacks contain bits. There is
one reserved instruction for increment and restart. This proves
composition costs; it does not implement the single-trial body. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Turing StateTransition BlockCheck Polynomial

/-- `some l` runs a body instruction; `none` returns a rejection to
the scheduler. Halting the TM itself signals acceptance. -/
structure Engine where
  K : Type
  [eq : DecidableEq K]
  [finiteStacks : Fintype K]
  input : K
  output : K
  counter : K
  sep : counter ≠ input
  L : Type
  [labels : Fintype L]
  start : L
  V : Type
  [states : Fintype V]
  reset : V
  body : L → TM2.Stmt (fun _ : K => Bool) (Option L) V

attribute [instance] Engine.eq Engine.finiteStacks Engine.labels Engine.states

namespace Engine
variable (e : Engine)

def machine : FinTM2 where
  K := e.K
  k₀ := e.input
  k₁ := e.output
  Γ := fun _ => Bool
  Λ := Option e.L
  main := some e.start
  σ := e.V
  initialState := e.reset
  m
    | some l => e.body l
    | none => .push e.counter (fun _ => true) (.goto fun _ => some e.start)

def frame (s : Tape) (i : ℕ) (l : Option e.L) : e.machine.Cfg :=
  TM2.Cfg.mk (Γ := fun _ : e.K => Bool) (some l) e.reset (fun k =>
    if k = e.counter then List.replicate i true else if k = e.input then s else [])

theorem init (s : Tape) : initList e.machine s = e.frame s 0 (some e.start) := by
  simp only [initList,frame,machine]
  congr 1
  funext k
  by_cases a : k = e.counter
  · subst k; simp [e.sep]
  by_cases b : k = e.input
  · subst k; simp [a]; rfl
  simp [a,b]

theorem restart (s : Tape) (i : ℕ) :
    e.machine.step (e.frame s i none) = some (e.frame s (i+1) (some e.start)) := by
  simp only [machine,FinTM2.step,frame,TM2.step,TM2.stepAux]
  congr 2
  funext k
  by_cases a : k = e.counter
  · subst k; simp [List.replicate_succ]
  simp [a]

def Steps (u v : e.machine.Cfg) (m : ℕ) :=
  Nonempty (EvalsToInTime e.machine.step u (some v) m)

variable {e} {u v w : e.machine.Cfg} {m n : ℕ}

theorem Steps.trans (a : e.Steps u v m) (b : e.Steps v w n) : e.Steps u w (n+m) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ a b⟩
theorem Steps.mono (a : e.Steps u v m) (le : m ≤ n) : e.Steps u v n := by
  obtain ⟨a⟩ := a
  exact ⟨a.toEvalsTo,a.steps_le_m.trans le⟩

variable (e)

theorem increment (s : Tape) (i : ℕ) :
    e.Steps (e.frame s i none) (e.frame s (i+1) (some e.start)) 1 :=
  ⟨⟨⟨1,e.restart s i⟩,le_rfl⟩⟩

theorem chain (s : Tape) (j m : ℕ)
    (reject : ∀ i < j, e.Steps (e.frame s i (some e.start)) (e.frame s i none) m) :
    e.Steps (initList e.machine s) (e.frame s j (some e.start)) (j*(1+m)) := by
  induction j with
  | zero =>
    rw [init,zero_mul]
    exact ⟨EvalsToInTime.refl ..⟩
  | succ j ih =>
    rw [Nat.succ_mul,add_comm (j*(1+m))]
    exact (ih (fun i hi => reject i (by omega))).trans
      ((reject j (Nat.lt_succ_self _)).trans (e.increment s j))

theorem execute (s out : Tape) (j m : ℕ)
    (reject : ∀ i < j, e.Steps (e.frame s i (some e.start)) (e.frame s i none) m)
    (accept : e.Steps (e.frame s j (some e.start)) (haltList e.machine out) m) :
    Nonempty (TM2OutputsInTime e.machine s (some out) (m+j*(1+m))) :=
  (e.chain s j m reject).trans accept

theorem monotone (p : ℕ[X]) {a b : ℕ} (le : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [eval_add,eval_add]; exact Nat.add_le_add hp hq
  | monomial n c => rw [eval_monomial,eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le n)

/-- The remaining implementation obligation, stated on *all* queries
and trial indices. No promise, approximation or success witness is
available at this boundary. -/
def Trial (p : ℕ[X]) :=
  ∀ (q : Query) (i : ℕ),
    let a := Search.trial q i
    let s := query.put q
    let stop := match check q a with
      | none => e.frame s i none
      | some _ => haltList e.machine (candidate.put a)
    e.Steps (e.frame s i (some e.start)) stop (p.eval (s.length+i))

noncomputable def time (P p : ℕ[X]) :=
  let m := p.comp (22*(4*X+7)+(X+1)+P)
  m+P*(1+m)

/-- Polynomial scheduling reduction only. A witness for `Trial`
is still required to conclude polynomial bit time. -/
theorem compose {p : ℕ[X]} (body : e.Trial p) (r d : ℕ) :
    ∃ Q : ℕ[X], ∀ (B : ℕ) (q : Query), Uniform.Promised r d B q →
      ∃ j, Uniform.Result q B j ∧ Nonempty (TM2OutputsInTime e.machine (query.put q)
        (some (candidate.put (Search.trial q j))) (Q.eval (Uniform.inputSize B q))) := by
  obtain ⟨P,h⟩ := Uniform.search r d
  refine ⟨time P p,fun B q a => ?_⟩
  obtain ⟨j,hj,f⟩ := h B q a
  let N := Uniform.inputSize B q
  let s := query.put q
  let m := p.eval (22*(4*N+7)+(N+1)+P.eval N)
  have le : s.length ≤ 22*(4*N+7)+(N+1) :=
    (query_len a.bits).trans (Nat.add_le_add_left (by unfold N Uniform.inputSize; omega) _)
  have cost (i : ℕ) (hi : i ≤ j) : p.eval (s.length+i) ≤ m :=
    monotone p (Nat.add_le_add le (hi.trans hj.le))
  have reject (i : ℕ) (hi : i < j) :
      e.Steps (e.frame s i (some e.start)) (e.frame s i none) m := by
    have g := body q i
    dsimp only at g
    rw [f.1.skipped i (Nat.zero_le _) hi] at g
    exact g.mono (cost i hi.le)
  have accept := body q j
  dsimp only at accept
  rw [f.1.accepted] at accept
  have run := (e.chain s j m reject).trans (accept.mono (cost j le_rfl))
  refine ⟨j,f,run.mono ?_⟩
  simp only [time,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat,eval_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _

end Engine
end ThreeBody.BlockLearn.Binary
