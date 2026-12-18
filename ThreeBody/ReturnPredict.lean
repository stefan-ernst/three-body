module

public import ThreeBody.ReturnHorizon
public import ThreeBody.ReturnProgram

/-! TB-98. Fixed-launch signed prediction, from geometric hypotheses
to a time-bounded binary program on the original rational input. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnCell
open BlockArc BlockCheck BlockLearn BlockLearn.Binary Polynomial Turing Spatial.Clip Set

theorem sound (q : Query) (c : Candidate) (ok : check (center q) c = some c.answer) :
    ∃ x v, Arc q.input x v q.T ∧
      (∀ y u, Arc q.input y u q.T → ∀ s ∈ uIcc 0 (q.T:ℝ), x s = y s ∧ v s = u s) ∧
      Real.sqrt (∑ i, (physical (x q.T) (v q.T) i - (restore q c.answer i:ℝ))^2) ≤
        1/2^q.p := by
  obtain ⟨x,v,arc,_,err⟩ := BlockCheck.sound _ _ ok
  have a := inertial (q := q) arc
  refine ⟨_,_,a,fun _ _ b _ hs => a.unique b hs,?_⟩
  simp only [residual]
  exact err

def size (T : ℚ) (p : ℕ) := T.num.natAbs.size + T.den.size + 1 + p + 1

private theorem length (q : Query) (T : ℚ) (j : ℕ) :
    query.len (ask q T j) ≤ query.len q + 2*size T j := by
  simp only [query,Wire.via_len,Wire.pair_len,Wire.unary_len,ask,Wire.rat_len,size]
  omega

private def Stopped (e : Engine) (u : Query) (t : ℕ) : Prop :=
  ∃ i, Search.First (center u) 0 i ∧
    Nonempty (TM2OutputsInTime e.machine (query.put u)
      (some (Program.output.put (Program.payload (i,u)))) t)

private theorem Program.Runs.schedule {e : Engine} {p : ℕ[X]} (run : Program.Runs e p)
    (q : Query) (B : ℕ) :
    ∃ Q : ℕ[X], ∀ (T : ℚ) (j : ℕ), let u := ask q T j
      Uniform.Promised 9 2 B (center u) → Stopped e u (Q.eval (size T j)) := by
  obtain ⟨P,search⟩ := Uniform.search 9 2
  let count := P.comp (C B + X)
  let body := p.comp (C (query.len q) + 2*X + count)
  refine ⟨body+count*(1+body),?_⟩
  intro T j u good
  obtain ⟨i,lim,res⟩ := search B _ good
  refine ⟨i,res.1,?_⟩
  have bound : i ≤ count.eval (size T j) := by
    simp only [count,eval_comp,eval_add,eval_C,eval_X]
    have eq : Uniform.inputSize B (center u) = B + size T j := by
      simp only [Uniform.inputSize,Uniform.dateBits,center,u,ask,size,add_assoc]
    rw [← eq]
    exact lim.le
  have cost : p.eval ((query.put u).length+i) ≤ body.eval (size T j) := by
    simp only [body,eval_comp,eval_add,eval_C,eval_mul,eval_ofNat,eval_X]
    exact Engine.monotone p (Nat.add_le_add (length q T j) bound)
  obtain ⟨h⟩ := run.first res.1
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  rw [eval_add,eval_mul,eval_add,eval_one]
  exact Nat.add_le_add cost (Nat.mul_le_mul bound (Nat.add_le_add_left cost _))

private theorem certify (e : Engine) (u : Query) (t : ℕ) (stop : Stopped e u t) :
    ∃ c : Candidate, check (center u) c = some c.answer ∧
      Nonempty (TM2OutputsInTime e.machine (query.put u)
        (some (answers.put (restore u c.answer) ++ candidate.put c)) t) ∧
      ∃ y w, Arc u.input y w u.T ∧
        (∀ z a, Arc u.input z a u.T → ∀ s ∈ uIcc 0 (u.T:ℝ), y s = z s ∧ w s = a s) ∧
        Real.sqrt (∑ j, (physical (y u.T) (w u.T) j - (restore u c.answer j:ℝ))^2) ≤
          1/2^u.p := by
  obtain ⟨i,first,out⟩ := stop
  let c := Search.trial (center u) i
  have ok : check (center u) c = some c.answer := first.accepted
  have wire : Program.output.put (Program.payload (i,u)) =
      answers.put (restore u c.answer) ++ candidate.put c := by
    unfold Program.output
    simp only [Trial.put_pair,Program.payload,Program.trial,c]
  rw [wire] at out
  exact ⟨c,ok,out,sound u c ok⟩

private theorem centered_promise {q : Query} {σ : ℚ}
    (pos : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (geom : Patched (center q) σ) :
    ∃ B, ∀ T p, (ask q T p).σ = σ → Uniform.Promised 9 2 B (center (ask q T p)) := by
  have dif : ∀ i j, i ≠ j → 0 < (center q).square i j :=
    fun i j h => by rw [square]; exact apart i j h
  obtain ⟨B,promise⟩ := geom.promised pos dif
  refine ⟨B,fun T p sign => ?_⟩
  have eq : center (ask q T p) = ask (center q) T p := rfl
  rw [eq]
  exact promise T p sign

/-- One finite machine before the launch. The polynomial comes after
the fixed launch and the choice of time direction, before both query
parameters. At zero the checker uses the positive direction. -/
def Prediction (P : Query → ℚ → Prop) : Prop :=
    ∃ e : Engine, ∀ (m : Body → ℚ) (x v : Points) (σ : ℚ),
      let q : Query := ⟨m,x,v,0,0⟩
      (∀ i, 0 < m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
       P (center q) σ →
      ∃ Q : ℕ[X], ∀ (T : ℚ) (p : ℕ), let u := ask q T p
        u.σ = σ → ∃ c : Candidate,
          check (center u) c = some c.answer ∧
          Nonempty (TM2OutputsInTime e.machine (query.put u)
            (some (answers.put (restore u c.answer) ++ candidate.put c)) (Q.eval (size T p))) ∧
          ∃ y w, Arc u.input y w u.T ∧
            (∀ z a, Arc u.input z a u.T → ∀ s ∈ uIcc 0 (u.T:ℝ), y s = z s ∧ w s = a s) ∧
            Real.sqrt (∑ i, (physical (y u.T) (w u.T) i - (restore u c.answer i:ℝ))^2) ≤
              1/2^u.p

theorem predict_of {P : Query → ℚ → Prop} (patch : ∀ q σ, P q σ → Patched q σ) :
    Prediction P := by
  obtain ⟨e,_,run⟩ := Program.compile
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  obtain ⟨B,promise⟩ := centered_promise (q := q) pos apart (patch _ _ geom)
  obtain ⟨Q,schedule⟩ := run.schedule q B
  refine ⟨Q,?_⟩
  intro T p u sign
  exact certify e u (Q.eval (size T p)) (schedule T p (promise T p sign))

theorem predict : Prediction Geometry := predict_of fun _ _ => Geometry.patched

end ThreeBody.ReturnCell
