module

public import ThreeBody.ReturnImmersion
public import ThreeBody.ReturnPairings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. No complex chart, static readout or visit rate as input.
One launch germ and compatible real sheets suffice at rank eight. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn BlockCheck Filter Metric Set
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G : M → Slide → Z} {x : M} {J : Vec 3}

theorem Pattern.charts [CompactSpace M] (t : Pattern p h S k G) (hm : ∀ i, 0 < p i)
    (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0)
    (dense : DenseRange (fun i : ℕ => S^[i] x))
    (rank : Function.Injective (fderiv ℝ (G x) 0))
    (spin : J 2 ≠ 0) (initial : Flat p J (G x)) :
    ∃ (D : M → Frame → CZ) (P : M → CZ → Frame) (r : ℝ),
      Charts p h S k D P r ∧ Sheets p h S D P G := by
  obtain ⟨r,hr,cover⟩ := t.cover hm (t.immersion safe hn hm dense rank)
    spin (t.propagate safe hn dense initial)
  unfold Covers at cover
  choose D P panel using cover
  have chart (y : M) (z) (hz : ‖z‖ ≤ 2*r) :
      AnalyticAt ℂ (D y) z ∧ ‖D y z - Chart.embed y.val‖ ≤ 1 ∧ P y (D y z) = z := by
    simpa only [t.center] using (panel y).1.chart z hz
  have inv (y : M) (u) (hu : ‖u - Chart.embed y.val‖ ≤ 2*r) :
      AnalyticAt ℂ (P y) u ∧ ‖P y u‖ ≤ 1 ∧ D y (P y u) = u := by
    apply (panel y).1.inverse
    rwa [t.center]
  refine ⟨D,P,r,⟨hr,t.step,t.inside,t.clear,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    fun y => (panel y).1.ground,?_,t.move,Chart.embed ∘ axesRead,fun y => (panel y).1.row⟩
  · intro y
    have zero : Chart.embed (0:Slide) = 0 := by funext i; simp
    simpa only [zero,map_zero,t.center] using (panel y).1.ground.self_of_nhds
  · exact fun y z hz => (chart y z (mem_closedBall_zero_iff.mp hz)).1
  · exact fun y z hz => (chart y z hz).2.1
  · exact fun y u hu => (inv y u (mem_closedBall_iff_norm.mp hu)).1
  · exact fun y u hu => (inv y u hu).2.1
  · exact fun y z hz => (chart y z (by linarith)).2.2
  · exact fun y u hu => (inv y u (by linarith)).2.2
  · intro y z hz
    exact (panel y).2 z (by rwa [Subtype.dist_eq,dist_eq_norm])
  · intro y
    simpa only [t.center] using (panel y).1.cal
  · intro y
    filter_upwards [(t.hol y).eventually_analyticAt,
      (t.hol y).continuousAt.eventually (t.room y).1.near,t.graph y] with a ha reg eq
    exact ⟨ha.differentiableAt,reg,eq⟩

/-- Real germs on the mesh closure. The orientation is only used to
select the two transverse spin rows; either sign of axial spin works. -/
def RealSheets (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ)
    (G : M → Slide → Z), x.val = graph q.input.p q.input.v ∧
    1 ≤ k ∧ σ ≠ 0 ∧ Cell.Safe q.m (σ/2^d) (2^k+1) ∧
    DenseRange (fun i : ℕ => S^[i] x) ∧ Pattern q.m (σ/2^d) S k G ∧
    Function.Injective (fderiv ℝ (G x) 0) ∧
    moment q.m x.val 2 ≠ 0 ∧ Flat q.m (moment q.m x.val) (G x)

theorem RealSheets.static {q : Query} {σ : ℚ} (a : RealSheets q σ) (hm : ∀ i, 0 < q.m i) :
    Static q σ := by
  obtain ⟨M,compact,S,x,d,k,G,start,hk,hn,safe,dense,t,rank,spin,initial⟩ := a
  obtain ⟨D,P,r,charts,sheets⟩ :=
    t.charts hm safe (div_ne_zero hn (by positivity)) dense rank spin initial
  exact ⟨M,S,d,k,8,10,D,P,r,G,start ▸ x.property,hk,hn,safe,charts,sheets⟩

theorem real_predict : ReturnCell.Prediction RealSheets := by
  obtain ⟨e,run⟩ := static_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.static pos)

end ThreeBody.ReturnRows
