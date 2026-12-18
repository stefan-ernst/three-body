module

public import ThreeBody.ReturnLaunchLinks

/-! TB-98. From three real cancellation tests at the launch to the
same common vector polynomial and signed, timed prediction. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc BlockLearn BlockCheck PredictionTarget ReturnGroup ReturnCell

variable {M : Set Z} [CompactSpace M] {p : Body → ℚ} {h : ℚ} {S : M → M}
  {x : M} {P : Rows5} {U : Fin 5 → Z} {k : ℕ} {q : Query} {σ : ℚ}

theorem Probes.localLaw (a : Probes p h S x P U) (m : Mesh p h S k)
    (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) {L : ℝ}
    (links : Links x L) (hl : 1 ≤ L) : ∃ R : Rotation S x, ∃ K Q r, LocalLaw R K Q r := by
  obtain ⟨B,G,V,f⟩ := a.patch m (minimal x)
  obtain ⟨R⟩ := f.rotation minimal m links hl
  obtain ⟨K,l⟩ := f.landing m R links hl
  obtain ⟨i,test⟩ := f.shifts m R l
  obtain ⟨D,hd,paths⟩ := l.links
  exact ⟨R,test.of_links m R paths hd⟩

theorem Mesh.approach (m : Mesh p h S k)
    (transport : Constrained p h S x ∨ BoundedKernel p h S x) :
    (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧ ∃ L : ℝ, 1 ≤ L ∧ Links x L := by
  obtain ⟨R⟩ := m.rotation transport
  obtain ⟨L,hl,paths⟩ : ∃ L : ℝ, 1 ≤ L ∧ Paths M L := by
    rcases transport with c|⟨_,_,_,_,L,_,paths,hl,_⟩
    · obtain ⟨_,_,_,L,_,_,paths,hl,_⟩ := c.estimates
      exact ⟨L,hl,paths⟩
    exact ⟨L,hl,paths⟩
  exact ⟨denseFrom R,L,hl,Filter.Eventually.of_forall fun z => paths z x⟩

def ProbeReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧
    (∃ L : ℝ, 1 ≤ L ∧ Links x L) ∧
    ∃ P U, Probes q.m (σ/2^d) S x P U

theorem ProbeReturns.real (a : ProbeReturns q σ) (pos : ∀ i, 0 < q.m i) : RealSheets q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,t,⟨L,hl,links⟩,P,U,h⟩ := a
  obtain ⟨R,K,Q,r,law⟩ := h.localLaw m t links hl
  exact law.real m start hk hn spin pos

theorem probes_predict : Prediction ProbeReturns := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.real pos)

end ThreeBody.ReturnRows
