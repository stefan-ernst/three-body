module

public import ThreeBody.ReturnDirections

/-! TB-98. Pointwise return displacements characterize the local
addition law. Conserved readings suffice without ambient closedness. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc BlockLearn BlockCheck Filter Topology Metric

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {A : Z → Rows5} {q : Query} {σ : ℚ} {L : ℝ}

theorem LocalLaw.shifts {R : Rotation S x} {K : Five → M} {Q : Z → Five} {r : ℝ}
    (a : LocalLaw R K Q r) : ∃ B i, ShiftTest S x (fderiv ℝ Q x.val) B i := by
  let P := fderiv ℝ Q x.val
  let F := observe P x ∘ point K
  have zero : F 0 = 0 := by simp [F,point,a.chart.start,observe_zero]
  have hol : AnalyticAt ℝ F 0 := by
    have h : AnalyticAt ℝ (observe P x) (point K 0) := by
      rw [point,a.chart.start]; exact observe_hol _ _
    exact h.comp a.chart.hol
  have tangent : fderiv ℝ F 0 = 1 := a.chart.projection.fderiv
  obtain ⟨H,back,left⟩ := immersion_readout hol (by rw [tangent]; exact Function.injective_id)
  have h0 : H 0 = 0 := by simpa only [zero] using left.self_of_nhds
  rw [zero] at back
  choose i hi using a.approach
  have d : AnalyticAt ℝ (fderiv ℝ F) (H 0) := by rw [h0]; exact hol.fderiv
  refine ⟨fderiv ℝ F ∘ H,i,a.chart.cut S,d.comp back,by rw [Function.comp_apply,h0,tangent],?_,?_⟩
  · intro u
    obtain ⟨v,t,_,eq⟩ := hi u
    have l := a.chart.cont.tendsto.comp t
    rw [a.chart.start] at l
    exact l.congr' (eq.mono fun _ h => h.symm)
  have t := a.chart.reader.tendsto
  rw [a.chart.zero] at t
  filter_upwards [a.chart.right,t.eventually (ball_mem_nhds _ a.pos),
    t.eventually left,t.eventually hol.eventually_analyticAt] with y inv small eq hf
  intro _ _ u
  let w := readAt Q y
  have e : H (obs P x y) = w := by
    change H (observe P x (K w).val) = w at eq
    rw [show K w = y from inv] at eq
    exact eq
  obtain ⟨v,sv,lim,hit⟩ := hi u
  have l := (hasFDerivWithinAt_univ.mpr hf.differentiableAt.hasFDerivAt).lim sv
    (Eventually.of_forall fun _ => Set.mem_univ _) lim
  rw [Function.comp_apply,e]
  refine l.congr' ?_
  filter_upwards [hit,sv.eventually (ball_mem_nhds _ a.pos)] with n hn vn
  conv_rhs => rw [← R.shift,hn,R.comm,← show K w = y from inv,a.add w small _ vn]
  rfl

theorem shiftTest_iff [CompactSpace M] (m : Mesh p h S k) (R : Rotation S x)
    (paths : Paths M L) (hl : 1 ≤ L) :
    (∃ P B i, ShiftTest S x P B i) ↔ StateTest S x := by
  rw [stateTest_iff R]
  constructor
  · rintro ⟨P,B,i,test⟩
    exact test.localLaw m R paths hl
  rintro ⟨K,Q,r,law⟩
  exact ⟨_,law.shifts⟩

structure Readings (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (A : Z → Rows5) : Prop where
  hol : AnalyticAt ℝ A x.val
  cut : Cut S x (A x)
  span : RowSpan M A
  carry : Carries p h S A
  control : ApproachControl p h S x A

theorem OrbitRows.readings [CompactSpace M] {n : ℕ} {g : Z → Fin n → ℝ}
    (a : OrbitRows p h S x A g) (m : Mesh p h S k) (hg : AnalyticAt ℝ g x.val)
    (hol : AnalyticAt ℝ A x.val) (span : RowSpan M A) (hl : 1 ≤ L) (paths : Paths M L)
    (joint : Joint A g x.val) (reach : ∀ y : M, ∃ i : ℕ, Joint A g (S^[i] y).val) :
    Readings p h S x A := by
  obtain ⟨U,cu,law⟩ := a.cofactor
  exact ⟨hol,m.cut (a.smooth.differentiable (by norm_num)) hg a.initial cu law joint,
    span,a.carries m,Or.inr ⟨a.dense,⟨L,hl,paths⟩,a.comparable m reach⟩⟩

def ShiftGeometry (S : M → M) (x : M) : Prop :=
  Nonempty (Rotation S x) ∧ (∃ L : ℝ, 1 ≤ L ∧ Paths M L) ∧ ∃ P B i, ShiftTest S x P B i

theorem Readings.shifts [CompactSpace M] (a : Readings p h S x A) (m : Mesh p h S k) :
    ShiftGeometry S x := by
  obtain ⟨⟨R⟩,L,hl,paths⟩ := a.control.action m a.carry
  obtain ⟨D,G,V,n⟩ := a.cut.normalize R a.hol
  exact ⟨⟨R⟩,⟨L,hl,paths⟩,A x,dual D,n.shifts m R a.carry paths hl a.span⟩

theorem ShiftTest.geometry [CompactSpace M] {P B i} (a : ShiftTest S x P B i)
    (m : Mesh p h S k) (transport : Constrained p h S x ∨ BoundedKernel p h S x) :
    ShiftGeometry S x := by
  refine ⟨m.rotation transport,?_,P,B,i,a⟩
  rcases transport with c|⟨_,_,_,_,L,_,paths,hl,_⟩
  · obtain ⟨_,_,_,L,_,_,paths,hl,_⟩ := c.estimates
    exact ⟨L,hl,paths⟩
  exact ⟨L,hl,paths⟩

def ShiftReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ ShiftGeometry S x

theorem ShiftReturns.real (a : ShiftReturns q σ) (pos : ∀ i, 0 < q.m i) : RealSheets q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,⟨R⟩,⟨L,hl,paths⟩,P,B,i,test⟩ := a
  obtain ⟨K,Q,r,law⟩ := test.localLaw m R paths hl
  exact law.real m start hk hn spin pos

theorem ShiftReturns.finite (a : ShiftReturns q σ) (pos : ∀ i, 0 < q.m i) :
    FiniteRules q σ := finite_iff.mpr (a.real pos)

theorem shifts_predict : ReturnCell.Prediction ShiftReturns := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.real pos)

end ThreeBody.ReturnRows
