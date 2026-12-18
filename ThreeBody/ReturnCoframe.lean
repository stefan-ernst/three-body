module

public import ThreeBody.ReturnRowRank

/-! TB-98. From a one-cell variational identity to common fits
and the signed binary machine, without a supplied chart. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc BlockLearn BlockCheck Filter Topology

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {A : Z → Rows5} {q : Query} {σ : ℚ}

structure Coframe (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (A : Z → Rows5) : Prop where
  hol : AnalyticAt ℝ A x.val
  closed : ∀ᶠ z in 𝓝 x.val, ∀ u v, fderiv ℝ A z u v = fderiv ℝ A z v u
  cut : Cut S x (A x)
  span : RowSpan M A
  carry : Carries p h S A
  control : ApproachControl p h S x A

theorem OrbitRows.coframe [CompactSpace M] {n : ℕ} {g : Z → Fin n → ℝ}
    (a : OrbitRows p h S x A g) (m : Mesh p h S k) (hg : AnalyticAt ℝ g x.val)
    (hol : AnalyticAt ℝ A x.val)
    (closed : ∀ᶠ z in 𝓝 x.val, ∀ u v, fderiv ℝ A z u v = fderiv ℝ A z v u)
    (span : RowSpan M A) {L : ℝ} (hl : 1 ≤ L) (paths : Paths M L)
    (joint : Joint A g x.val) (reach : ∀ y : M, ∃ i : ℕ, Joint A g (S^[i] y).val) :
    Coframe p h S x A := by
  obtain ⟨U,cu,law⟩ := a.cofactor
  exact ⟨hol,closed,m.cut (a.smooth.differentiable (by norm_num)) hg a.initial cu law joint,
    span,a.carries m,Or.inr ⟨a.dense,⟨L,hl,paths⟩,a.comparable m reach⟩⟩

theorem Coframe.localLaw [CompactSpace M] (a : Coframe p h S x A) (m : Mesh p h S k) :
    ∃ R : Rotation S x, ∃ K Q r, LocalLaw R K Q r := by
  obtain ⟨⟨R⟩,L,hl,paths⟩ := a.control.action m a.carry
  obtain ⟨Q,hol,zero,der⟩ := analytic_primitive a.hol a.closed
  have sum := a.carry.localSum m R paths hl zero der
  obtain ⟨K,r,law⟩ := sum.localLaw hol zero m a.carry der a.span a.cut
  exact ⟨R,K,Q,r,law⟩

theorem Coframe.stateTest [CompactSpace M] (a : Coframe p h S x A) (m : Mesh p h S k) :
    StateTest S x := by
  obtain ⟨R,K,Q,r,law⟩ := a.localLaw m
  exact (stateTest_iff R).mpr ⟨K,Q,r,law⟩

def RowReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ) (A : Z → Rows5),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ Coframe q.m (σ/2^d) S x A

theorem RowReturns.real (a : RowReturns q σ) (pos : ∀ i, 0 < q.m i) : RealSheets q σ := by
  obtain ⟨M,compact,S,x,d,k,A,start,hk,hn,m,spin,rows⟩ := a
  obtain ⟨R,K,Q,r,law⟩ := rows.localLaw m
  exact law.real m start hk hn spin pos

theorem RowReturns.finite (a : RowReturns q σ) (pos : ∀ i, 0 < q.m i) :
    FiniteRules q σ := finite_iff.mpr (a.real pos)

theorem rows_predict : ReturnCell.Prediction RowReturns := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.real pos)

end ThreeBody.ReturnRows
