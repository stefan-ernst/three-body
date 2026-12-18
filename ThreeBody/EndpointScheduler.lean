module
public import ThreeBody.BlockComplete

/-! TB-119. Link a sequence of answer trials to the finite binary
scheduler. Include the converse: no execution can halt between trials
or return a different bit string. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck Polynomial Turing StateTransition

abbrev AttemptFn := Query → ℕ → Option Answer
def packet (f : AttemptFn) (x : ℕ × Query) :=
  Link.packet (query.put x.2) x.1 ((f x.2 x.1).map answers.put)

def BodyRuns (f : AttemptFn) (e : Engine) (P : ℕ[X]) :=
  ∀ q i, e.Steps (e.frame (query.put q) i (some e.start))
    (match f q i with
    | none => e.frame (query.put q) i none
    | some y => haltList e.machine (answers.put y)) (P.eval (query.len q+i))

theorem link {f : AttemptFn} (h : Pass Trial.request.put (packet f)) :
    ∃ (e : Engine) (P : ℕ[X]), BodyRuns f e P := by
  obtain ⟨a,p,k⟩ := h
  refine ⟨Link.engine (Link.wrap a),p.comp (X+1)+4*X+7,fun q i => ?_⟩
  have run := (k (i,q)).2
  change Acts a (unary.put i ++ query.put q)
    (Link.packet (query.put q) i ((f q i).map answers.put))
    (p.eval (Trial.request.len (i,q))) at run
  rw [Trial.request,pair_len,unary_len] at run
  have t := Link.link _ (Link.wrap_run run)
  have cost : 1+(1+(2*i+2)+p.eval (i+1+query.len q)+(1+(2*i+2))) ≤
      (p.comp (X+1)+4*X+7).eval (query.len q+i) := by
    simp only [eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
    rw [show i+1+query.len q = query.len q+i+1 by omega]
    omega
  have r := t.mono cost
  cases eq : f q i <;> rw [eq] at r <;> exact r

def Outputs (e : Engine) (q : Query) (y : Answer) (t : ℕ) :=
  Nonempty (TM2OutputsInTime e.machine (query.put q) (some (answers.put y)) t)

variable {f : AttemptFn} {e : Engine} {P : ℕ[X]} {q : Query}

theorem paid (a : BodyRuns f e P) (stop : ℕ) (hit : f q stop ≠ none) :
    ∃ j ≤ stop, ∃ y, f q j = some y ∧
      Outputs e q y ((P+X*(1+P)).eval (query.len q+stop)) := by
  classical
  have ex : ∃ i, f q i ≠ none := ⟨_,hit⟩
  let j := Nat.find ex
  have le : j ≤ stop := Nat.find_min' ex hit
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec ex)
  let m := P.eval (query.len q+stop)
  have reject (i) (hi : i < j) : e.Steps (e.frame (query.put q) i (some e.start))
      (e.frame (query.put q) i none) m := by
    have r := a q i
    rw [not_not.mp (Nat.find_min ex hi)] at r
    exact r.mono (Engine.monotone P (by omega))
  have r := a q j
  change f q j = some y at hy
  rw [hy] at r
  have t := e.execute (query.put q) (answers.put y) j m reject
    (r.mono (Engine.monotone P (by omega)))
  refine ⟨j,le,y,hy,Engine.Steps.mono (e := e) t ?_⟩
  rw [eval_add,eval_mul,eval_X,eval_add,eval_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem before {σ : Type} {step : σ → Option σ} {x y z : σ}
    (a : EvalsTo step x (some y)) (b : EvalsTo step x (some z)) (stop : step y = none) :
    b.steps ≤ a.steps := by
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have r := b.evals_in_steps
  rw [hk,add_comm _ k,Function.iterate_add_apply,Function.iterate_succ_apply',
    a.evals_in_steps] at r
  change (flip bind step)^[k] (step y) = some z at r
  rw [stop,Function.iterate_fixed (show flip bind step none = none from rfl)] at r
  contradiction

theorem halt_injective (tm : FinTM2) : Function.Injective (haltList tm) := by
  intro x y h
  have same := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simp only [haltList] at same
  split at same
  · exact (Equiv.cast (rfl : List (tm.Γ tm.k₁) = _)).symm.injective same
  · contradiction

/-- Even without a per-trial time bound, restarting on every ineligible
slot forces a halting execution to reach at least one eligible index. -/
theorem counter_lower {eligible : ℕ → Prop} {z : e.machine.Cfg}
    (restart : ∀ i, ¬ eligible i → Nonempty (EvalsTo e.machine.step
      (e.frame (query.put q) i (some e.start)) (some (e.frame (query.put q) i none))))
    (r : EvalsTo e.machine.step (initList e.machine (query.put q)) (some z))
    (stop : e.machine.step z = none) : ∃ i ≤ r.steps, eligible i := by
  by_contra! no
  have many (j : ℕ) (hj : j ≤ r.steps+1) :
      ∃ w : EvalsTo e.machine.step (initList e.machine (query.put q))
      (some (e.frame (query.put q) j (some e.start))), j ≤ w.steps := by
    induction j with
    | zero => rw [e.init]; exact ⟨EvalsTo.refl ..,le_rfl⟩
    | succ j ih =>
      obtain ⟨w,le⟩ := ih (by omega)
      obtain ⟨u⟩ := restart j (no j (by omega))
      refine ⟨EvalsTo.trans _ _ _ _ (EvalsTo.trans _ _ _ _ w u) ⟨1,e.restart _ _⟩,?_⟩
      change j+1 ≤ 1+(u.steps+w.steps)
      omega
  obtain ⟨w,le⟩ := many (r.steps+1) le_rfl
  exact Nat.not_succ_le_self _ (le.trans (before r w stop))

theorem terminal (a : BodyRuns f e P) {z : e.machine.Cfg}
    (r : EvalsTo e.machine.step (initList e.machine (query.put q)) (some z))
    (stop : e.machine.step z = none) :
    ∃ j ≤ r.steps, ∃ y, f q j = some y ∧ z = haltList e.machine (answers.put y) := by
  have hit : ∃ i ≤ r.steps, f q i ≠ none := by
    refine counter_lower (eligible := fun i => f q i ≠ none) ?_ r stop
    intro i no
    have v := a q i
    rw [not_not.mp no] at v
    exact ⟨v.some.toEvalsTo⟩
  obtain ⟨i,le,hi⟩ := hit
  obtain ⟨j,hj,y,hy,⟨v⟩⟩ := paid a i hi
  have u := v.toEvalsTo
  change EvalsTo _ _ (some (haltList e.machine (answers.put y))) at u
  have eq := Nat.le_antisymm (before u r rfl) (before r u stop)
  have t := r.evals_in_steps
  rw [eq,u.evals_in_steps] at t
  exact ⟨j,hj.trans le,y,hy,Option.some.inj t.symm⟩

end ThreeBody.EndpointTensor.Machine
