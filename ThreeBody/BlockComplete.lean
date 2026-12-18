module
public import ThreeBody.BlockTreeTime
public import ThreeBody.BlockOneScale

/-! TB-70. From encoded launches to accepted binary certificates.
The implementation and cost of a trial have no analytic hypotheses.
Only the proof of termination of search uses the finite-horizon promise. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire BlockArc BlockCheck Visit Cache

namespace Trial

variable {ι : Type} {s : Scope ι} {a : ι → Seed}

theorem prepare
    (x : s.Has data (fun i => (a i).x)) (z : s.Has state (fun i => (a i).z))
    (k : s.Has unary (fun i => (a i).k.val)) :
    s.Has arg (fun i => (a i).initial) := by
  have n := x.map ((Fast.fst Scan.unary Scan.unary).comp header)
  refine (n.pair (x.pair (k.pair (z.pair (freshBooks x))))).congr ?_
  intro i; simp only [Seed.initial,Seed.input,Seed.freshBook,Seed.c,Seed.plan]

theorem compileOne
    (x : s.Has data (fun i => (a i).x)) (z : s.Has state (fun i => (a i).z))
    (k : s.Has unary (fun i => (a i).k.val)) (r : Coord) :
    s.Has Dense.core (fun i => Dense.expand (Setup.column ((a i).k,r)
      ((a i).c.build (a i).x.2 (a i).z))) := by
  have raw := prepare (a := a) x z k
  have h : Visit.Done s a r (fun i => (a i).c.n)
      (fun i => (a i).c.build (a i).x.2 (a i).z)
      (fun i => books (c := (a i).c) (a i).c.n
        ((a i).plan.run (a i).c.n (a i).freshBook (a i).z).2) := by
    apply Pass.congr (Pass.seq raw ((Seed.execute r).pull a)) (fun _ => rfl)
    intro i; simp only [Seed.receive,Setup.build,Plan.learn,Seed.freshBook,Seed.plan]
  have row := h.part.head Dense.vs Dense.panelScan.list
  have layers := (h.part.tail Dense.vs).map (Fast.reverse Dense.panelScan)
  have col := x.cap.apply₂ (s.constant rat 1) (Fast.repeatList Scan.rat)
  refine (row.pair (layers.pair col)).congr ?_
  intro i
  simpa only [Seed.c] using Graph.finish (c := (a i).c) ((a i).k,r)
    ((a i).c.build (a i).x.2 (a i).z)

theorem compileAll {z : Data → Start} (h : Fast data state z)
    (dy : ∀ x : Data, x.1.1.Dyadic (z x)) (r : Coord) :
    Compiled (fun x k => Setup.column (k,r) (x.1.1.build x.2 (z x))) := by
  let n (x : Data) := x.1.1.D+1
  let a (p : Σ x, Fin (n x)) : Seed := ⟨p.1,p.2,z p.1,dy _⟩
  apply Scope.Has.gen Dense.cs (source.start.map (Fast.succ.comp degree))
  exact compileOne (a := a) (source.start.up n) ((source.start.map h).up n)
    (source.counter n) r

theorem traces : Traces :=
  ⟨compileAll center (fun x => x.1.1.launch_grid x.2),
    fun r j => compileAll (shifted j) (fun x => x.1.1.bump_grid x.2 j) r⟩

theorem implementation : ∃ (e : Engine) (p : Polynomial ℕ), e.Trial p :=
  from_columns (from_traces traces)
end Trial

open Turing

theorem finite_horizon : ∃ e : Engine, FiniteGuarantee e := by
  obtain ⟨e,p,h⟩ := Trial.implementation
  exact ⟨e,Engine.oneScale h⟩

/-- One finite bit machine, independent even of the growth exponents.
The polynomial charges all rejected trials, acceptance and output. -/
theorem launch_only :
    ∃ e : Engine, ∀ r d : ℕ, ∃ Q : Polynomial ℕ, ∀ (B : ℕ) (q : Query),
      Uniform.Promised r d B q → ∃ j, Uniform.Result q B j ∧
        Nonempty (TM2OutputsInTime e.machine (query.put q)
          (some (candidate.put (Search.trial q j))) (Q.eval (Uniform.inputSize B q))) := by
  obtain ⟨e,p,h⟩ := Trial.implementation
  exact ⟨e,e.compose h⟩
end ThreeBody.BlockLearn.Binary
