module
public import ThreeBody.EndpointFallback
public import ThreeBody.PredictionTarget
public import ThreeBody.ReturnHorizon
import Mathlib.Tactic.Positivity

/-! TB-119. One finite machine, ordinary domain and either cost bound.
The machine does not receive an index, branch, or cost polynomial. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck Polynomial Spatial.Clip Turing

theorem tensor_sound {q : Query} {i : ℕ} {y : Answer} (ok : fallback q i = some y) :
    Correct q.input q.T q.p (fun j => (y j:ℝ)) := by
  unfold fallback at ok
  split at ok
  · rw [EndpointTensor.trial_eq] at ok
    split at ok
    · rename_i pass
      cases ok
      exact EndpointSquare.Plan.sound pass.2
    · contradiction
  · contradiction

theorem sound {q : Query} {i : ℕ} {y : Answer} (ok : race fallback q i = some y) :
    Correct q.input q.T q.p (fun j => (y j:ℝ)) := by
  unfold race at ok
  split at ok
  · rename_i pass
    cases ok
    unfold Trial.accepted at pass
    obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp pass
    obtain ⟨_,_,_,rfl,_⟩ := evidence _ _ h
    exact BlockCheck.sound _ _ h
  · exact tensor_sound ok

theorem cap_delay {q : Query} {i : ℕ} {y : Answer} (ok : fallback q i = some y) :
    |q.T| ≤ (i.unpair.2:ℚ) := by
  unfold fallback at ok
  split at ok
  · rename_i ready
    let a := task (i,q)
    have unit : |q.T / 2^a.n| ≤ 1 := ready.1
    rw [abs_div,abs_of_pos (show (0:ℚ) < 2^a.n by positivity),
      div_le_iff₀ (by positivity),one_mul] at unit
    have le : 2^a.n ≤ i.unpair.2 := (covers ..).2.2.trans ready.2
    exact unit.trans (by exact_mod_cast le)
  · contradiction

theorem delay {q : Query} {i : ℕ} {y : Answer} (ok : fallback q i = some y) :
    |q.T| ≤ (i:ℚ) :=
  (cap_delay ok).trans (by exact_mod_cast Nat.unpair_right_le i)

theorem tensor_hit {q : Query} {i : ℕ} (ok : EndpointTensor.trial q i ≠ none) :
    fallback q (Nat.pair i (price q (plan i q.p))) ≠ none := by
  have unit : |(plan i q.p).h q| ≤ 1 := by
    rw [EndpointTensor.trial_eq] at ok
    split at ok
    · exact (by assumption : |(plan i q.p).h q| ≤ 1 ∧ (plan i q.p).Test q).1
    · contradiction
  simpa only [fallback,Ready,task,Nat.unpair_pair,unit,le_refl,and_self,↓reduceIte] using ok

theorem fixed_stop (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ P : ℕ[X], ∀ p, ∃ i ≤ P.eval p, fallback {q with p := p} i ≠ none := by
  obtain ⟨b,n,d,unit,all⟩ := EndpointSquare.Plan.uniform q ordinary
  let i := Nat.pair b (Nat.pair n d)
  obtain ⟨P,h⟩ := polynomial (scale q.m (q.T/2^n)) d (2*(n+1)) n
  refine ⟨(C i+P+1)^2,fun p => ?_⟩
  let r := {q with p := p}
  have eq : plan i r.p = ⟨b,n,d+p⟩ := by simp [plan,EndpointSquare.decode,i,r]
  have hit : EndpointTensor.trial r i ≠ none := by
    rw [EndpointTensor.trial_eq,eq,ite_eq_left ⟨unit,all p⟩]
    exact Option.some_ne_none _
  refine ⟨_,?_,tensor_hit hit⟩
  rw [eq,eval_pow,eval_add,eval_one,eval_add,eval_C,← h]
  exact (Search.pair_lt (Nat.lt_succ_of_le (Nat.le_add_right ..))
    (Nat.lt_succ_of_le (Nat.le_add_left ..))).le

def Answered (e : Engine) (q : Query) (t : ℕ) :=
  ∃ y, Outputs e q y t ∧ Correct q.input q.T q.p (fun i => (y i:ℝ))

theorem more {e : Engine} {q : Query} {t u : ℕ} (h : Answered e q t) (le : t ≤ u) :
    Answered e q u := by
  obtain ⟨y,run,ok⟩ := h
  exact ⟨y,Engine.Steps.mono (e := e) run le,ok⟩

structure General (e : Engine) (P : ℕ[X]) : Prop where
  halts : ∀ (q : Query) (z : e.machine.Cfg),
    StateTransition.EvalsTo e.machine.step (initList e.machine (query.put q)) (some z) →
    e.machine.step z = none → ∃ y, z = haltList e.machine (answers.put y) ∧
      Correct q.input q.T q.p (fun j => (y j:ℝ))
  fixed : ∀ q : Query, (q.T:ℝ) ∈ domain q.input →
    ∃ Q : ℕ[X], ∀ p, Answered e {q with p := p} (Q.eval p)
  tensor : ∀ q i, EndpointTensor.trial q i ≠ none →
    Answered e q (P.eval (query.len q + Nat.pair i (price q (plan i q.p))))

variable {e : Engine} {P : ℕ[X]}

theorem general {f : AttemptFn} {U : ℕ[X]} (a : BodyRuns f e U)
    (ok : ∀ {q i y}, f q i = some y → Correct q.input q.T q.p (fun j => (y j:ℝ)))
    (keep : ∀ {q i}, fallback q i ≠ none → f q i ≠ none) :
    General e (U+X*(1+U)) := by
  let P := U+X*(1+U)
  have early (q : Query) (i : ℕ) (hit : fallback q i ≠ none) :
      Answered e q (P.eval (query.len q+i)) := by
    obtain ⟨_,_,y,h,r⟩ := paid a i (keep hit)
    exact ⟨y,r,ok h⟩
  refine ⟨?_,?_,fun q i h => early _ _ (tensor_hit h)⟩
  · intro q z run stop
    obtain ⟨_,_,y,h,eq⟩ := terminal a run stop
    exact ⟨y,eq,ok h⟩
  · intro q ordinary
    obtain ⟨Q,k⟩ := fixed_stop q ordinary
    refine ⟨P.comp (C (query.len q)+X+Q),fun p => ?_⟩
    obtain ⟨i,le,h⟩ := k p
    rw [eval_comp]
    apply more (early _ _ h)
    apply Engine.monotone P
    rw [eval_add,eval_add,eval_C,eval_X]
    refine Nat.add_le_add ?_ le
    simp only [query,via_len,pair_len,unary_len]
    omega

theorem General.valid (a : General e P) (q : Query) (out : Tape)
    (h : Nonempty (TM2Outputs e.machine (query.put q) (some out))) :
    ∃ y, out = answers.put y ∧ Correct q.input q.T q.p (fun j => (y j:ℝ)) := by
  obtain ⟨y,eq,ok⟩ := a.halts q (haltList e.machine out) h.some rfl
  exact ⟨y,halt_injective _ eq,ok⟩

theorem General.domain_iff (a : General e P) (q : Query) :
    (q.T:ℝ) ∈ domain q.input ↔ ∃ out, Nonempty (TM2Outputs e.machine (query.put q) (some out)) := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := a.fixed q h
    obtain ⟨y,⟨r⟩,_⟩ := k q.p
    exact ⟨answers.put y,⟨r.toEvalsTo⟩⟩
  · rintro ⟨out,r⟩
    obtain ⟨_,_,x,v,sol,_⟩ := a.valid q out r
    exact ⟨x,v,sol⟩

/-- The table-only program never calls the block learner. Its unary
schedule alone costs at least the magnitude of the date. -/
theorem tensor_only : ∃ (e : Engine) (P : ℕ[X]), General e P ∧
    ∀ q y t, Outputs e q y t → |q.T| ≤ (t:ℚ) := by
  obtain ⟨e,U,a⟩ := link fallback_run
  refine ⟨e,_,general a tensor_sound (fun h => h),fun q y t r => ?_⟩
  obtain ⟨i,le,_,ok,_⟩ := terminal a (q := q) (z := haltList e.machine (answers.put y))
    r.some.toEvalsTo rfl
  exact (delay ok).trans (by exact_mod_cast le.trans r.some.steps_le_m)

structure Guarantees (e : Engine) (P : ℕ[X]) : Prop extends General e P where
  block : ∀ q i, check q (Search.trial q i) ≠ none → Answered e q (P.eval (query.len q+i))
  fast : ∀ q y t, Outputs e q y t → (t:ℚ) < |q.T| →
    ∃ i ≤ t, check q (Search.trial q i) = some y

theorem of_runs {U : ℕ[X]} (a : BodyRuns (race fallback) e U) :
    Guarantees e (U+X*(1+U)) := by
  refine ⟨general a sound ?_,?_,?_⟩
  · intro q i hit
    unfold race
    split
    · exact Option.some_ne_none _
    · exact hit
  · intro q i ok
    have pass : Trial.accepted (i,q) = true := Option.isSome_iff_ne_none.mpr ok
    have hit : race fallback q i ≠ none := by rw [race,ite_eq_left pass]; exact Option.some_ne_none _
    obtain ⟨_,_,y,h,r⟩ := paid a i hit
    exact ⟨y,r,sound h⟩
  · intro q y t r lt
    obtain ⟨i,le,z,hit,eq⟩ := terminal a (q := q) (z := haltList e.machine (answers.put y))
      r.some.toEvalsTo rfl
    have bound := le.trans r.some.steps_le_m
    unfold race at hit
    split at hit
    · rename_i pass
      have same := halt_injective _ eq
      have parse := answers.parse y []
      rw [same,answers.parse] at parse
      obtain rfl := (Prod.mk.inj parse).1
      cases hit
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp pass
      obtain ⟨_,_,_,rfl,_⟩ := evidence _ _ h
      exact ⟨i,bound,h⟩
    · exact (not_lt.mpr ((delay hit).trans (by exact_mod_cast bound)) lt).elim

theorem universal : ∃ (e : Engine) (P : ℕ[X]), Guarantees e P := by
  obtain ⟨e,_,a⟩ := implementation
  exact ⟨e,_,of_runs a⟩

theorem Guarantees.horizons (a : Guarantees e P) (r d : ℕ) :
    ∃ Q : ℕ[X], ∀ B q, Uniform.Promised r d B q → Answered e q (Q.eval (Uniform.inputSize B q)) := by
  obtain ⟨W,w⟩ := Uniform.search r d
  refine ⟨P.comp (22*(4*X+7)+(X+1)+W),fun B q h => ?_⟩
  obtain ⟨i,le,first,_⟩ := w B q h
  simp only [eval_comp,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  apply more (a.block q i (by rw [first.accepted]; exact Option.some_ne_none _))
  exact Engine.monotone P (Nat.add_le_add ((query_len h.bits).trans
    (Nat.add_le_add_left (by unfold Uniform.inputSize; omega) _)) le.le)

/-- The same query-only machine under TB-98's geometry on the supplied
launch. The growth polynomial is fixed before choosing date and precision. -/
theorem Guarantees.recurrent (a : Guarantees e P) (q : Query) (σ : ℚ)
    (pos : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (geom : ReturnCell.Geometry q σ) :
    ∃ Q : ℕ[X], ∀ T p, (ReturnCell.ask q T p).σ = σ →
      Answered e (ReturnCell.ask q T p)
        (Q.eval (T.num.natAbs.size + T.den.size + 1 + p + 1)) := by
  obtain ⟨B,promise⟩ := geom.promised pos apart
  obtain ⟨W,w⟩ := a.horizons 9 2
  refine ⟨W.comp (C B+X),fun T p sign => ?_⟩
  rw [eval_comp,eval_add,eval_C,eval_X]
  simpa only [Uniform.inputSize,Uniform.dateBits,ReturnCell.ask,add_assoc] using
    w B _ (promise T p sign)

theorem Guarantees.transfer (a : Guarantees e P)
    {A : PredictionTarget.Algorithm} {Q : ℕ[X]} {B : ℕ} {μ T : ℚ}
    {y : PredictionTarget.Launch} {p : ℕ} {c : Candidate}
    (h : PredictionTarget.Paid A Q B μ y T p c) :
    let q := PredictionTarget.query μ y T p
    Answered e q ((P.comp Q).eval (Uniform.inputSize B q)) := by
  intro q
  obtain ⟨_,j,t,first,_,_,cost⟩ := h
  have count : j+1 ≤ ∑ i ∈ Finset.range (j+1), candidate.len (Search.trial q i) := by
    calc
      _ = ∑ _i ∈ Finset.range (j+1), 1 := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [candidate,via_len,dep_len,unary_len]
        omega
  rw [eval_comp]
  apply more (a.block q j (by rw [first.accepted]; exact Option.some_ne_none _))
  change t + query.len q + (∑ i ∈ Finset.range (j+1), candidate.len (Search.trial q i)) ≤
    Q.eval (Uniform.inputSize B q) at cost
  exact Engine.monotone P (le_trans (by omega) cost)

open Filter

/-- A single machine both on and off the spatial grid. The answer
can come from either branch, even where a block certificate exists. -/
def FullGridThrough (D : ℕ → ℚ) : Prop :=
  ∃ (e : Engine) (P : ℕ[X]), Guarantees e P ∧
  ∃ μ : ℚ, 0 < μ ∧ ∃ (a : PredictionTarget.Anchor) (η : ℝ), 0 < η ∧
  ∃ Q : ℕ[X], ∀ᶠ B : ℕ in atTop, ∃ G : Finset PredictionTarget.Launch,
    η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧ ∀ y ∈ G,
    PredictionTarget.embed y ∈ PredictionTarget.box a ∧ PredictionTarget.dyadic B y ∧
    ∀ T : ℚ, |T| ≤ D B → ∀ p : ℕ,
      Answered e (PredictionTarget.query μ y T p)
        (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1))

theorem grid_through {D : ℕ → ℚ} (verified : PredictionTarget.GridThrough D) :
    FullGridThrough D := by
  obtain ⟨e,P,h⟩ := universal
  obtain ⟨μ,hm,a,_,η,_,_,pos,_,_,_,Q,ev⟩ := verified
  refine ⟨e,P,h,μ,hm,a,η,pos,P.comp Q,ev.mono fun B hb => ?_⟩
  obtain ⟨mesh,G,all,card,sub,size,g⟩ := hb
  rw [card] at size
  refine ⟨G,size,fun y hy => ?_⟩
  obtain ⟨inside,dy⟩ := (all y).mp (sub hy)
  obtain ⟨_,_,_,_,_,_,dates⟩ := g y hy
  refine ⟨inside,dy,fun T ht p => ?_⟩
  obtain ⟨_,paid,_⟩ := dates T ht p
  exact h.transfer paid

def FullGrid : Prop := FullGridThrough PredictionTarget.horizon

theorem grid (verified : PredictionTarget.R16c) : FullGrid := grid_through verified

end ThreeBody.EndpointTensor.Machine
