module

public import ThreeBody.EndpointSignExpansion

/-! TB-108. Discharge both expansion hypotheses of the v5 replay
theorem. Only the price in the length of the integer input is supplied.
The communication-only specialization has no solver price assumption. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck BlockLearn.Binary Storage Polynomial
open Request (Solver)

theorem expansion :
    ∃ S : ℕ[X], (∀ r, wire.len (question r) ≤ S.eval (Request.wire.len r)) ∧
      ∀ q d, wire.len (violation q d) ≤ S.eval (Request.checkWire.len (q,d)) := by
  refine ⟨Sized.questionCost + Sized.checkCost,?_,?_⟩
  · intro r
    rw [eval_add]
    exact (Sized.discovery r le_rfl).trans (Nat.le_add_right ..)
  · intro q d
    rw [eval_add]
    exact (Sized.verification q d le_rfl).trans (Nat.le_add_left ..)

def Rate (pay : Tape → ℕ) (P : ℕ[X]) :=
  ∀ a, pay (wire.put a) ≤ P.eval (wire.len a)

theorem rates (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ {pay}, Rate pay P → Rates pay Q Q := by
  obtain ⟨S,left,right⟩ := expansion
  refine ⟨S+1+P.comp S,?_⟩
  intro pay rate
  have cost {a k} (le : wire.len a ≤ S.eval k) : price pay a ≤ (S+1+P.comp S).eval k := by
    rw [eval_add,eval_add,eval_one,eval_comp]
    exact Nat.add_le_add (Nat.add_le_add_right le _) ((rate a).trans (Engine.monotone P le))
  exact ⟨fun r => cost (left r),fun q d => cost (right q d)⟩

theorem communication :
    ∃ Q : ℕ[X], ∀ (q : Query) (n : ℕ) (oracle : Solver),
      ∃ xs : List Formula, (xs.map fun a => wire.len a + 1).sum ≤
          Request.solverCost q Q n + Request.checkCost q Q n ∧
        ∀ other, (∀ a ∈ xs, other (wire.put a) = oracle (wire.put a)) →
          run q n other = run q n oracle := by
  obtain ⟨Q,h⟩ := rates 0
  exact ⟨Q,fun q n oracle => transcript q n oracle (h (pay := fun _ => 0) (fun _ => Nat.zero_le _))⟩

/-- A single polynomial for a general grid. The learner transcript
is bounded even on false answers. The final violation question and
physical conclusion below use the promise and a truthful oracle. -/
theorem uniform (P : ℕ[X]) :
    ∃ R : ℕ[X], ∀ {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
      {u : Monomials c} {pay : Tape → ℕ}, Layout g q f u h → Rate pay P →
      ∀ oracle : Solver,
        let build := fun o => Request.build g q (Request.ceiling g h f.D u.D) (ask o)
        let bound := R.eval (query.len q + budget g h f.D u.D)
        ∃ xs : List Formula, (xs.map (price pay)).sum ≤ bound ∧
          (∀ other, (∀ a ∈ xs, other (wire.put a) = oracle (wire.put a)) → build other = build oracle) ∧
          ∀ {C W : Carriers} {A : Maps} {L : ℝ},
            g.Promise q C W A L → Answers oracle → EndpointForms.view (EndpointRelation.start q) ∈ C g.m →
            let d := build oracle
            (xs.map (price pay)).sum + price pay (violation q d) ≤ bound ∧
            EndpointDomain.Pass q d ∧ Correct q.input q.T q.p (fun k => (d.answer k : ℝ)) := by
  obtain ⟨Q,hQ⟩ := rates P
  obtain ⟨R,hR⟩ := Request.uniform Q Q
  refine ⟨R+R,?_⟩
  intro b c n h g q f u pay sz rate oracle
  obtain ⟨_,tree,good⟩ := hR sz (hQ rate).ask (hQ rate).check
  obtain ⟨xs,le,same⟩ := determining tree oracle
  dsimp only
  rw [eval_add]
  refine ⟨xs,le.trans (Nat.le_add_right ..),same,?_⟩
  intro C W A L pr ok initial
  obtain ⟨fee,pass,out⟩ := good pr (accurate ok _) initial
  exact ⟨Nat.add_le_add le ((check_le ..).trans fee),pass,out⟩

end ThreeBody.EndpointDiscovery.Signs
