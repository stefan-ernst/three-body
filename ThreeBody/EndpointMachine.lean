module
public import ThreeBody.EndpointFallback
public import ThreeBody.PredictionTarget

/-! TB-119. One finite machine, ordinary domain and either cost bound.
The machine does not receive an index, branch, or cost polynomial. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck Polynomial Spatial.Clip Turing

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
  · unfold fallback at ok
    split at ok
    · rw [EndpointTensor.trial_eq] at ok
      split at ok
      · rename_i pass
        cases ok
        exact EndpointSquare.Plan.sound pass.2
      · contradiction
    · contradiction

theorem tensor_hit {q : Query} {i : ℕ} (ok : EndpointTensor.trial q i ≠ none) :
    race fallback q (Nat.pair i (price q (plan i q.p))) ≠ none := by
  have unit : |(plan i q.p).h q| ≤ 1 := by
    rw [EndpointTensor.trial_eq] at ok
    split at ok
    · exact (by assumption : |(plan i q.p).h q| ≤ 1 ∧ (plan i q.p).Test q).1
    · contradiction
  unfold race
  split
  · exact Option.some_ne_none _
  · simpa only [fallback,Ready,task,Nat.unpair_pair,unit,le_refl,and_self,↓reduceIte] using ok

theorem fixed_stop (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ P : ℕ[X], ∀ p, ∃ i ≤ P.eval p, race fallback {q with p := p} i ≠ none := by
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

structure Guarantees (e : Engine) (P : ℕ[X]) : Prop where
  halts : ∀ (q : Query) (z : e.machine.Cfg),
    StateTransition.EvalsTo e.machine.step (initList e.machine (query.put q)) (some z) →
    e.machine.step z = none → ∃ y, z = haltList e.machine (answers.put y) ∧
      Correct q.input q.T q.p (fun j => (y j:ℝ))
  valid : ∀ (q : Query) (out : Tape), Nonempty (TM2Outputs e.machine (query.put q) (some out)) →
    ∃ y, out = answers.put y ∧ Correct q.input q.T q.p (fun j => (y j:ℝ))
  fixed : ∀ q : Query, (q.T:ℝ) ∈ domain q.input →
    ∃ Q : ℕ[X], ∀ p, Answered e {q with p := p} (Q.eval p)
  block : ∀ q i, check q (Search.trial q i) ≠ none → Answered e q (P.eval (query.len q+i))
  tensor : ∀ q i, EndpointTensor.trial q i ≠ none →
    Answered e q (P.eval (query.len q + Nat.pair i (price q (plan i q.p))))

theorem universal : ∃ (e : Engine) (P : ℕ[X]), Guarantees e P := by
  obtain ⟨e,U,a⟩ := implementation
  let P := U+X*(1+U)
  have early (q : Query) (i : ℕ) (hit : race fallback q i ≠ none) :
      Answered e q (P.eval (query.len q+i)) := by
    obtain ⟨_,_,y,ok,r⟩ := paid a i hit
    exact ⟨y,r,sound ok⟩
  refine ⟨e,P,?_,?_,?_,?_,fun q i ok => early _ _ (tensor_hit ok)⟩
  · intro q z run stop
    obtain ⟨_,y,h,eq⟩ := terminal a run stop
    exact ⟨y,eq,sound h⟩
  · intro q out run
    obtain ⟨_,y,h,eq⟩ := only a run
    exact ⟨y,eq,sound h⟩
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
  · intro q i ok
    apply early
    have pass : Trial.accepted (i,q) = true := Option.isSome_iff_ne_none.mpr ok
    rw [race,ite_eq_left pass]
    exact Option.some_ne_none _

variable {e : Engine} {P : ℕ[X]}
theorem Guarantees.domain_iff (a : Guarantees e P) (q : Query) :
    (q.T:ℝ) ∈ domain q.input ↔ ∃ out, Nonempty (TM2Outputs e.machine (query.put q) (some out)) := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := a.fixed q h
    obtain ⟨y,⟨r⟩,_⟩ := k q.p
    exact ⟨answers.put y,⟨r.toEvalsTo⟩⟩
  · rintro ⟨out,r⟩
    obtain ⟨_,_,x,v,sol,_⟩ := a.valid q out r
    exact ⟨x,v,sol⟩

theorem Guarantees.horizons (a : Guarantees e P) (r d : ℕ) :
    ∃ Q : ℕ[X], ∀ B q, Uniform.Promised r d B q → Answered e q (Q.eval (Uniform.inputSize B q)) := by
  obtain ⟨W,w⟩ := Uniform.search r d
  refine ⟨P.comp (22*(4*X+7)+(X+1)+W),fun B q h => ?_⟩
  obtain ⟨i,le,first,_⟩ := w B q h
  simp only [eval_comp,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  apply more (a.block q i (by rw [first.accepted]; exact Option.some_ne_none _))
  exact Engine.monotone P (Nat.add_le_add ((query_len h.bits).trans
    (Nat.add_le_add_left (by unfold Uniform.inputSize; omega) _)) le.le)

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
def FullGrid : Prop :=
  ∃ (e : Engine) (P : ℕ[X]), Guarantees e P ∧
  ∃ μ : ℚ, 0 < μ ∧ ∃ (a : PredictionTarget.Anchor) (η : ℝ), 0 < η ∧
  ∃ Q : ℕ[X], ∀ᶠ B : ℕ in atTop, ∃ G : Finset PredictionTarget.Launch,
    η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧ ∀ y ∈ G,
    PredictionTarget.embed y ∈ PredictionTarget.box a ∧ PredictionTarget.dyadic B y ∧
    ∀ T : ℚ, |T| ≤ 2^(B/5) → ∀ p : ℕ,
      Answered e (PredictionTarget.query μ y T p)
        (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1))

theorem grid (verified : PredictionTarget.R16c) : FullGrid := by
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

end ThreeBody.EndpointTensor.Machine
