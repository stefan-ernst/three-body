module

public import ThreeBody.ReturnDescent
public import ThreeBody.ReturnMinimal
public import ThreeBody.ReturnReal

/-! TB-98. A single launch disk with a bounded return test is
equivalent to the carrier-wide real-sheet criterion. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn BlockCheck Set

def Single (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ)
    (U : Set M) (N : ℕ) (g : Slide → Z) (a : M → Slide),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧
    DenseRange (fun i : ℕ => S^[i] x) ∧ Mesh q.m (σ/2^d) S k ∧
    Window q.m (σ/2^d) S x U N g a ∧ Function.Injective (fderiv ℝ g 0) ∧
    moment q.m x.val 2 ≠ 0 ∧ Flat q.m (moment q.m x.val) g

theorem single_iff {q : Query} {σ : ℚ} : Single q σ ↔ RealSheets q σ := by
  constructor
  · rintro ⟨M,c,S,x,d,k,U,N,g,a,start,hk,hn,dense,m,w,rank,spin,flat⟩
    obtain ⟨G,t,rfl⟩ := w.pattern m dense
    exact ⟨M,c,S,x,d,k,G,start,hk,hn,m.safe,dense,t,rank,spin,flat⟩
  · rintro ⟨M,c,S,x,d,k,G,start,hk,hn,safe,dense,t,rank,spin,flat⟩
    obtain ⟨U,N,a,w,_⟩ := t.localOffsets safe dense rank
    exact ⟨M,c,S,x,d,k,U,N,G x,a,start,hk,hn,dense,t.mesh safe,w,rank,spin,flat⟩

theorem single_predict : ReturnCell.Prediction Single := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (single_iff.mp geom)

end ThreeBody.ReturnRows
