module

public import ThreeBody.ReturnLimits
public import ThreeBody.ReturnOrigin
public import ThreeBody.ReturnFinite
import Mathlib.Tactic.Positivity

/-! TB-98. Two routes from launch variations to one signed
predictor. A countable spectrum on a five-dimensional landing
chart collapses to the identity on a smaller neighborhood. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc BlockLearn BlockCheck Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {K : Five → M} {Q : Z → Five} {R : Rotation S x} {r : ℝ}

theorem LocalLaw.identity (a : LocalLaw R K Q r) :
    ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → jet S K Q i = ContinuousLinearMap.id ℝ Five := by
  have c := a.chart.reader.tendsto
  rw [a.chart.zero] at c
  filter_upwards [a.chart.right,c.eventually (ball_mem_nhds _ a.pos),
    c.eventually (eventually_eventually_nhds.mpr a.chart.left)] with y inv small left
  rintro i rfl
  let w := readAt Q (S^[i] x)
  have shift : Tendsto (fun v => w+v) (𝓝 0) (𝓝 w) := by
    simpa using (show Continuous (fun v => w+v) by fun_prop).tendsto 0
  have same : actionAt S K Q i =ᶠ[𝓝 0] fun v => w+v := by
    filter_upwards [ball_mem_nhds _ a.pos,shift.eventually left] with u hu e
    have eq := a.add w small u hu
    rw [show K w = S^[i] x from inv,R.shift] at eq
    rw [actionAt,eq]
    exact e
  exact ((hasFDerivAt_id (𝕜 := ℝ) (0:Five)).const_add w).congr_of_eventuallyEq same |>.fderiv

theorem Landing.spectrum_iff (l : Landing x K Q) (m : Mesh p h S k) (R : Rotation S x) :
    Spectrum S x K Q ↔ ∃ r, LocalLaw R K Q r := by
  constructor
  · intro spec
    obtain ⟨r,hr,law⟩ := l.local_add m R spec
    exact ⟨r,l,hr,law⟩
  rintro ⟨r,a⟩
  let I := ContinuousLinearMap.id ℝ Five
  refine ⟨{I},countable_singleton _,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr a.identity] with y near
  have same (n : ℕ → ℕ) (arrive : Tendsto (fun j => S^[n j] x) atTop (𝓝 y)) :
      Tendsto (fun j => jet S K Q (n j)) atTop (𝓝 I) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [arrive.eventually near] with j hj
    exact (hj _ rfl).symm
  constructor
  · rintro A ⟨n,_,endpt,lim⟩
    exact tendsto_nhds_unique lim (same n endpt)
  obtain ⟨n,late,endpt⟩ := lateVisits R y
  exact ⟨I,⟨n,late,endpt,same n endpt⟩,Function.surjective_id⟩

/-- The first option couples finite growth bounds with filling.
The second uses bounded transport, with no quantitative filling
or assumption that nonsingular limits exist. -/
def Variations (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ)
    (K : Five → M) (Q : Z → Five), x.val = graph q.input.p q.input.v ∧
    1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧ moment q.m x.val 2 ≠ 0 ∧ Landing x K Q ∧
    ((Constrained q.m (σ/2^d) S x ∧ Spectrum S x K Q) ∨
     (BoundedKernel q.m (σ/2^d) S x ∧ Thin S x K Q))

theorem Mesh.rotation [CompactSpace M] (m : Mesh p h S k)
    (a : Constrained p h S x ∨ BoundedKernel p h S x) : Nonempty (Rotation S x) := by
  rcases a with a|a
  · have inside (y : M) : ‖scaled k y‖ ≤ 1/2 := by
      have eq := congrArg norm (raw_input k y)
      rw [raw,norm_smul,norm_pow,Complex.norm_ofNat,inputPoint,Chart.norm_embed,Chart.norm_embed] at eq
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^k by positivity)).mp
      rw [eq,mul_one_div]
      exact m.inside y
    exact (a.returns m.safe inside).rotation
  exact (a.action m.safe m.step (fun y => (m.small y).le) m.cont m.along).1

theorem LocalLaw.real [CompactSpace M] {q : Query} {σ : ℚ} {d : ℕ}
    (a : LocalLaw R K Q r) (m : Mesh q.m (σ/2^d) S k)
    (start : x.val = graph q.input.p q.input.v) (hk : 1 ≤ k) (hn : σ ≠ 0)
    (spin : moment q.m x.val 2 ≠ 0) (hm : ∀ i, 0 < q.m i) : RealSheets q σ := by
  have ne := div_ne_zero hn (show (2:ℚ)^d ≠ 0 by positivity)
  have bal := m.balanced ne R.orbit (by rw [start]; rfl)
  exact ⟨M,inferInstance,S,x,d,k,expanded R K,start,hk,hn,m.safe,R.orbit,a.pattern m bal,
    a.rank m bal hm,spin,a.flat m bal ne⟩

theorem Variations.real {q : Query} {σ : ℚ} (v : Variations q σ) (hm : ∀ i, 0 < q.m i) :
    RealSheets q σ := by
  obtain ⟨M,compact,S,x,d,k,K,Q,start,hk,hn,m,spin,l,test⟩ := v
  have both : Nonempty (Rotation S x) ∧ Spectrum S x K Q := by
    rcases test with ⟨a,spec⟩ | ⟨a,thin⟩
    · exact ⟨m.rotation (.inl a),spec⟩
    · exact l.bounded m a thin
  obtain ⟨⟨R⟩,spec⟩ := both
  obtain ⟨r,a⟩ := (l.spectrum_iff m R).mp spec
  exact a.real m start hk hn spin hm

theorem Variations.finite {q : Query} {σ : ℚ} (v : Variations q σ) (hm : ∀ i, 0 < q.m i) :
    FiniteRules q σ := finite_iff.mpr (v.real hm)

theorem variations_predict : ReturnCell.Prediction Variations := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.real pos)

end ThreeBody.ReturnRows
