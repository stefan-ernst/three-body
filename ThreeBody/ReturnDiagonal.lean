module

public import ThreeBody.ReturnRays

/-! TB-98. Characterization by actual returns and first-order
state pairs. No chart or Jacobian cluster is an input. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc BlockLearn BlockCheck Filter Topology

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Z →L[ℝ] Five} {q : Query} {σ : ℚ}

/-- The static equations can be the original cofactor constraints
if their derivative separates the kernel of the five observables. -/
theorem Mesh.cut (a : Mesh p h S k) {m : ℕ} {g : Z → Fin m → ℝ}
    (dg : Differentiable ℝ g) (hol : AnalyticAt ℝ g x.val) (zero : g x.val = 0)
    {U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field (fun i => (p i:ℝ)) z) = U z (g z))
    (rank : ∀ v, P v = 0 → fderiv ℝ g x.val v = 0 → v = 0) : Cut S x P := by
  refine ⟨m,g,hol,Eventually.of_forall ?_,rank⟩
  rintro _ i rfl
  induction i with
  | zero => exact zero
  | succ i ih =>
    rw [Function.iterate_succ_apply',← a.step]
    exact ReturnCell.preserve a.safe (a.small _).le ih dg U cu law

def StateTest (S : M → M) (x : M) : Prop :=
  ∃ (P : Z →L[ℝ] Five) (d : Five → Five), Cut S x P ∧ Diagonal S x P d ∧ Pairs S x P

theorem stateTest_iff [CompactSpace M] (R : Rotation S x) :
    StateTest S x ↔ ∃ K Q r, LocalLaw R K Q r := by
  constructor
  · rintro ⟨P,d,cut,diag,pairs⟩
    obtain ⟨H,G,dec⟩ := cut.decoder diag pairs R
    obtain ⟨r,a⟩ := dec.amplifier R
    obtain ⟨K,law⟩ := a.localLaw dec pairs R
    exact ⟨K,_,_,law⟩
  rintro ⟨K,Q,r,a⟩
  obtain ⟨d,diag⟩ := a.diagonal
  exact ⟨_,d,a.chart.cut S,diag,a.pairs⟩

def StateReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (Constrained q.m (σ/2^d) S x ∨ BoundedKernel q.m (σ/2^d) S x) ∧
    StateTest S x

theorem states_iff : StateReturns q σ ↔ Variations q σ := by
  constructor
  · rintro ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,transport,test⟩
    obtain ⟨R⟩ := m.rotation transport
    obtain ⟨K,Q,r,a⟩ := (stateTest_iff R).mp test
    have spec := (a.chart.spectrum_iff m R).mpr ⟨r,a⟩
    refine ⟨M,compact,S,x,d,k,K,Q,start,hk,hn,m,spin,a.chart,?_⟩
    rcases transport with b|b
    · exact Or.inl ⟨b,spec⟩
    obtain ⟨D,count,near⟩ := spec
    exact Or.inr ⟨b,D,count,near.mono fun _ h => h.1⟩
  rintro ⟨M,compact,S,x,d,k,K,Q,start,hk,hn,m,spin,l,test⟩
  have transport := test.imp And.left And.left
  obtain ⟨R⟩ := m.rotation transport
  have spec : Spectrum S x K Q := by
    rcases test with ⟨_,s⟩|⟨b,thin⟩
    · exact s
    exact (l.bounded m b thin).2
  exact ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,transport,
    (stateTest_iff R).mpr ⟨K,Q,(l.spectrum_iff m R).mp spec⟩⟩

theorem StateReturns.finite (a : StateReturns q σ) (pos : ∀ i, 0 < q.m i) :
    FiniteRules q σ := (states_iff.mp a).finite pos

theorem states_predict : ReturnCell.Prediction StateReturns := by
  obtain ⟨e,run⟩ := variations_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (states_iff.mp geom)

end ThreeBody.ReturnRows
