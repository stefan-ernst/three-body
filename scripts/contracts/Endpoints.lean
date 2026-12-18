import Certificate
import ThreeBody.EndpointAlgebraic

namespace Review
open ThreeBody BlockCheck

-- Require the same physical conclusion for each endpoint verifier.
-- In particular, an implication assuming the existence of a flight is weaker.
def predicts (q : Query) (z : Answer) : Prop :=
  let moves := motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T
  ∃ x v, moves x v ∧
    (∀ y u, moves y u → ∀ t ∈ Set.Icc (min 0 (q.T:ℝ)) (max 0 (q.T:ℝ)),
      x t = y t ∧ v t = u t) ∧ accurate (x q.T) (v q.T) z q.p

private theorem physical_result {q : Query} {z : Answer}
    (h : BlockArc.Correct q.input q.T q.p (fun i => (z i : ℝ))) : predicts q z := by
  obtain ⟨x,v,sol,unique,err⟩ := h
  exact ⟨x,v,(arc ..).mp sol,fun y u g => unique y u ((arc ..).mpr g),(readout ..).mp err⟩

theorem relations (q : Query) (c : EndpointRelation.Data) (ok : EndpointRelation.Pass q c) :
    predicts q c.answer := physical_result (EndpointRelation.sound ok)

theorem domains (q : Query) (c : EndpointDomain.Data) (ok : EndpointDomain.Pass q c) :
    predicts q c.answer := physical_result (EndpointDomain.sound ok)

theorem exact_leaf (q : Query) (c : EndpointDomain.Data) (l : EndpointLeaf.Law)
    (ok : EndpointLeaf.Pass q c l) : predicts q c.answer :=
  physical_result (EndpointLeaf.sound ok)

theorem algebraic_leaf (q : Query) (c : EndpointDomain.Data) (l : EndpointAlgebraic.Law)
    (ok : EndpointAlgebraic.Pass q c l) : predicts q c.answer :=
  physical_result (EndpointAlgebraic.sound ok)

end Review
