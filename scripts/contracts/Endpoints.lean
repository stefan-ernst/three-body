import Certificate
import ThreeBody.EndpointAlgebraic
import ThreeBody.EndpointGuard
import ThreeBody.EndpointAtlas
import ThreeBody.EndpointSearch
import ThreeBody.EndpointTableSize
import ThreeBody.EndpointCompression
import ThreeBody.ReturnAddress
import ThreeBody.ReturnPhaseLoss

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

-- No promised separation, gain, future samples, trial, or external solver.
theorem square_sound (q : Query) (z : Answer) (ok : EndpointSquare.run q = some z) :
    predicts q z := physical_result (EndpointSquare.sound ok)

theorem square_domain (q : Query) :
    (∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) ↔
      ∃ j, (∀ i < j, ¬ (EndpointSquare.decode i).Test q) ∧ (EndpointSquare.decode j).Test q ∧
        EndpointSquare.run q = some ((EndpointSquare.decode j).result q) := by
  constructor
  · rintro ⟨x,v,h⟩
    exact EndpointSquare.first q ⟨x,v,(arc ..).mpr h⟩
  · rintro ⟨j,_,_,h⟩
    obtain ⟨x,v,sol,_⟩ := square_sound _ _ h
    exact ⟨x,v,sol⟩

theorem square_all_bits (q : Query) (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) :
    ∃ z : ℕ → Answer, ∀ p, EndpointSquare.run {q with p := p} = some (z p) ∧
      accurate (x q.T) (v q.T) (z p) p := by
  have sol := (arc q.input q.T x v).mpr h
  obtain ⟨y,u,z,_,uniq,out,_⟩ := EndpointSquare.representation q ⟨x,v,sol⟩
  obtain ⟨ey,eu⟩ := uniq x v sol _ Set.right_mem_uIcc
  rw [← ey,← eu]
  exact ⟨z,fun p => ⟨(out p).1,(readout ..).mp (out p).2⟩⟩

theorem tensor_sound (q : Query) (z : Answer) (ok : EndpointTensor.run q = some z) :
    predicts q z := physical_result (EndpointTensor.sound ok)

-- Sum actual binary encodings, including every intermediate level of
-- every trial that can reach the table builder up to the fixed stop.
open EndpointTensor in
theorem tensor_search (q : Query) (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) :
    ∃ s, ∃ P : Polynomial ℕ, ∀ p,
      (∃ j ≤ s, (∀ i < j, trial {q with p := p} i = none) ∧
        ∃ z, trial {q with p := p} j = some z ∧ run {q with p := p} = some z ∧
          accurate (x q.T) (v q.T) z p) ∧
      (∑ i ∈ Finset.range (s+1),
        let a := plan i p
        if |a.h q| ≤ 1 then ∑ n ∈ Finset.range (a.n+1),
          ((EndpointTensor.wire _).put (compile q.m (a.h q) a.d a.exponent n)).length
        else 0) ≤ P.eval p := by
  have sol := (arc q.input q.T x v).mpr h
  obtain ⟨s,P,all⟩ := compressed q ⟨x,v,sol⟩
  refine ⟨s,P,fun p => ?_⟩
  obtain ⟨⟨j,le,skip,z,pass,ok⟩,size⟩ := all p
  obtain ⟨y,u,_,uniq,err⟩ := EndpointTensor.sound ok
  obtain ⟨ey,eu⟩ := uniq x v sol _ Set.right_mem_uIcc
  rw [← ey,← eu]
  exact ⟨⟨j,le,skip,z,pass,ok,(readout ..).mp err⟩,size⟩

theorem exact_leaf (q : Query) (c : EndpointDomain.Data) (l : EndpointLeaf.Law)
    (ok : EndpointLeaf.Pass q c l) : predicts q c.answer :=
  physical_result (EndpointLeaf.sound ok)

theorem algebraic_leaf (q : Query) (c : EndpointDomain.Data) (l : EndpointAlgebraic.Law)
    (ok : EndpointAlgebraic.Pass q c l) : predicts q c.answer :=
  physical_result (EndpointAlgebraic.sound ok)

-- The answer must be for the requested T, including its fractional part,
-- even though the table was built for a different rational horizon.
theorem interior_date (q : Query) (b : ReturnAddress.Ticket) (ok : ReturnAddress.Pass q b) :
    predicts q b.answer := physical_result (ReturnAddress.sound ok)

-- Subtract the action-dependent frequency, not just a translation.
-- Charge one factor H on the radius c/H and retain the full variation.
open Metric in
theorem action_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E × E → E × E) (ω : E → E) (x : E × E)
    (A : E × E →L[ℂ] E × E) (B : E →L[ℂ] E) (t : ℝ)
    (c C H : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (df : HasFDerivAt F A x) (dw : HasFDerivAt ω B x.2)
    (hol : ∀ v : E × E, ‖v‖ = 1 → DiffContOnCl ℂ
      (fun z : ℂ => let y := x + z • v; F y - (y.1 + (t:ℂ) • ω y.2, y.2)) (ball 0 (c/H)))
    (drift : ∀ y ∈ sphere x (c/H), ‖F y - (y.1 + (t:ℂ) • ω y.2, y.2)‖ ≤ C/H^18)
    (v : E × E) :
    ‖A v - (v.1 + (t:ℂ) • B v.2, v.2)‖ ≤ C/(c*H^17) * ‖v‖ := by
  have hp : 0 < H := by linarith
  rw [show C/(c*H^17) = C/H^18/(c/H) by field_simp]
  exact ReturnPhaseLoss.compensated F ω x A B t (by positivity) (by positivity) df dw hol drift v

-- R20d: the scalar transport and the state band must compose together.
-- The existence of a short guard and of the fits is a paper hypothesis.
theorem guarded {X : Type*} [PseudoMetricSpace X] (U : Set X) (Q : X → ℝ)
    (P R : X → Set X) (rep A : X → X) (d r ε L : ℝ)
    (pos : ∀ x ∈ U, 0 ≤ Q x)
    (hd : 0 ≤ d) (small : 2*d ≤ 1) (hl : 1 ≤ L) (hr : 0 ≤ r) (fine : 4*ε ≤ r)
    (tube : ∀ x ∈ U, dist (rep x) x ≤ ε)
    (fit : ∀ x ∈ U, ∀ p ∈ P x, dist p (A (rep x)) ≤ ε)
    (cover : ∀ x ∈ U, ∃ p ∈ R x, dist p (A (A (rep x))) ≤ ε)
    (gain : ∀ x ∈ U, ∀ y ∈ U,
      dist (A (rep y)) (A (A (rep x))) ≤ L * dist (rep y) (A (rep x)))
    (x y z : X) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (start : Q x ≤ 1-2*d) (mid : (1-d)*Q y ≤ Q x) (last : (1-d)*Q z ≤ Q y)
    (first : ∃ p ∈ P x, dist y p ≤ r) (second : ∃ p ∈ P y, dist z p ≤ r) :
    Q y ≤ 1-d ∧ (1-2*d)*Q z ≤ Q x ∧ ∃ p ∈ R x, dist z p ≤ 2*(L+1)*r := by
  have c := EndpointGuard.compose rep A pos hd small hl hr fine tube fit cover gain
    (x := x) (y := y) ⟨hx,start⟩ ⟨hy,mid,first⟩
  exact ⟨c.2.1.2,(c.2.2 z ⟨hz,last,second⟩).2⟩

theorem alternation (p : Polynomial ℝ) (n : ℕ) (a b : Fin n → ℝ)
    (order : ∀ i, a i < b i) (sep : ∀ i j, i < j → b i ≤ a j)
    (sign : ∀ i, p.eval (a i) * p.eval (b i) < 0) : n ≤ p.natDegree :=
  EndpointGuard.oscillations p a b order sep sign

-- R20e: the proof may choose one path for the worst patch. Its
-- cost is a single suffix bound times length, not a power of the bound.
theorem atlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (w : ℕ → E) (B T : ℕ → E →L[ℝ] E)
    (x y z u : E) (ε K M δ : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (he : 0 ≤ ε)
    (pin : ‖w 0‖ ≤ ε) (last : T k (w k) = w k)
    (chain : ∀ i < k, T (i+1) (B i (w i)) = T i (w i))
    (cost : ∀ i ≤ k, ‖T i‖ ≤ M)
    (step : ∀ i < k, ‖w (i+1)-B i (w i)‖ ≤ ε)
    (worst : ‖x‖ ≤ K*(‖u‖+ε)) (seam : ‖u‖ ≤ ‖y‖+ε)
    (near : δ < ‖x‖ → 2*K*‖y-z‖ ≤ ‖x‖)
    (sample : ‖z‖ ≤ K*(‖w k‖+ε))
    (budget : 8*K^2*((k+1 : ℝ)*M*ε) ≤ δ) : ‖x‖ ≤ δ :=
  EndpointAtlas.refine k w B T hk hm he pin last chain cost step worst seam near sample budget


-- R20g: shared-register circuit degree bound is independent of the tree syntax.
theorem compression_dag_iterate (p : Polynomial ℚ) (hd : 2 ≤ p.natDegree)
    (N : ℕ) {w : ℕ} (gs : List (EndpointCompression.Gate w))
    (init : Fin w → Polynomial ℚ) (hinit : ∀ i, (init i).natDegree ≤ 1)
    (out : Fin w)
    (hout : EndpointCompression.runGates gs init out =
      EndpointCompression.iteratePol p N) : N ≤ gs.length :=
  EndpointCompression.dag_circuit_size_ge_iterate hd N gs init hinit out hout

theorem compression_tree_iterate (p : Polynomial ℚ) (hd : 2 ≤ p.natDegree)
    (N : ℕ) (e : EndpointCompression.Expr)
    (h : e.poly = EndpointCompression.iteratePol p N) : N ≤ e.size :=
  EndpointCompression.circuit_size_ge_iterate hd N e h

end Review
