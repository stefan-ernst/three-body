module

public import ThreeBody.EndpointOneAnswer
public import ThreeBody.EndpointAffineWire
public import ThreeBody.BlockSpace
public import ThreeBody.EndpointScheduler

/-! TB-108. One finite binary machine, all queries. Emit a tagged
expanded record or a single negative bit. Both paths halt. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.OneStage.Clock
open BlockArc BlockCheck BlockLearn.Binary Wire Storage Turing Polynomial

private theorem pin (r : Query) :
    EndpointForms.maskForm (EndpointForms.seed (EndpointForms.launch r)) =
    [EndpointForms.box 0 fun k => MvPolynomial.X (EndpointForms.leftVar k) -
      MvPolynomial.C (EndpointForms.launch r k)] := by
  simp only [EndpointForms.maskForm,EndpointForms.seed,List.map_cons,List.map_nil,
    EndpointForms.leftRow,EndpointForms.box,List.map_flatMap,map_sub,map_add,
    MvPolynomial.rename_X,MvPolynomial.rename_C]

theorem serialize {ι : Type} {s : Scope ι} {q : ι → Query} (x : s.Has query q)
    (ok : ∀ i, fits (q i) = true) : s.Has recordWire (fun i => record (q i)) := by
  have first := Affine.box (a := fun i => EndpointForms.launch (q i))
    EndpointForms.leftVar (s.constant rat 0) (fun k => x.map (Input.phys k))
  have last := Affine.box (a := fun i => answer (q i)) (fun k => .inr (.inl k))
    (x.map Input.tolerance) (component x ok)
  have stages := (first.pair last).singleton (Affine.form_scan.pair Affine.form_scan)
  have y := Scope.Has.index (a := fun i => answer (q i)) physical (component x ok)
  have w := (radius_run x ok).pair ((orders x).2.pair (stages.pair y))
  refine Pass.congr w (fun _ => rfl) ?_
  intro i
  change _ = recordWire.put (record (q i))
  rw [record,pin]
  rfl

def reply (q : Query) : Tape :=
  if fits q then true :: recordWire.put (record q) else [false]

theorem reply_eq (q : Query) : reply q = match run q with
    | none => [false]
    | some v => true :: recordWire.put (v.expand q) := by
  rw [run_eq,reply]
  split <;> rfl

theorem prefix_program : Pass query.put reply := by
  let s : Scope Query := ⟨_,query,Scan.query,id⟩
  have x : s.Has query id := s.start
  refine Scope.dispatch (s := s) (t := fits) (v := reply) (test x) ?_ ?_
  · let f : {q // fits q = true} → Query := Subtype.val
    have v := serialize (x.on f) (fun i => i.property)
    refine (v.flag true).congr (fun _ => rfl) ?_
    intro i
    rw [reply,ite_eq_left i.property]
    rfl
  · let f : {q // fits q = false} → Query := Subtype.val
    refine Pass.congr ((s.on f).constant bit false) (fun _ => rfl) ?_
    intro i
    rw [reply,i.property]
    rfl

theorem timed : ∃ (e : Engine) (P : ℕ[X]), ∀ q : Query,
    Nonempty (TM2OutputsInTime e.machine (query.put q) (some (reply q))
      (P.eval (query.len q))) := by
  obtain ⟨a,p,program⟩ := prefix_program
  let body := a.seq (Code.push .aux true)
  let e := Link.engine body
  refine ⟨e,1+(p+1),fun q => ?_⟩
  have run := (program q).2 ⟨[],[],[],[]⟩ [] []
  rw [List.append_nil,List.append_nil] at run
  have done : body.Runs (Link.initial (query.put q) 0) (Link.final (reply q))
      (p.eval (query.len q)+1) := run.seq (Code.write .aux true _)
  change e.Steps (initList e.machine _) (haltList e.machine _) _
  rw [e.init,eval_add,eval_one,eval_add,eval_one]
  exact Link.link body (out := some (reply q)) done

/-- One clock and one storage bound, uniform over the success and
failure paths. Stack usage includes input, output and scratch. -/
theorem resources : ∃ (e : Engine) (P S : ℕ[X]), ∀ q : Query,
    Nonempty (TM2OutputsInTime e.machine (query.put q) (some (reply q))
      (P.eval (query.len q))) ∧
    ∀ z : e.machine.Cfg, StateTransition.EvalsTo e.machine.step
      (initList e.machine (query.put q)) (some z) →
        ∑ k : e.K, (z.stk k).length ≤ S.eval (query.len q) := by
  obtain ⟨e,P,t⟩ := timed
  obtain ⟨b,space⟩ := e.space
  refine ⟨e,P,C (Fintype.card e.K) * (X + P * C b),fun q => ⟨t q,?_⟩⟩
  intro z r
  obtain ⟨h⟩ := t q
  let done : StateTransition.EvalsTo e.machine.step (initList e.machine (query.put q))
    (some (haltList e.machine (reply q))) := h.toEvalsTo
  have le := (EndpointTensor.Machine.before done r rfl).trans h.steps_le_m
  rw [eval_mul,eval_C,eval_add,eval_X,eval_mul,eval_C]
  exact (space _ z r).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))

end ThreeBody.EndpointDiscovery.OneStage.Clock
