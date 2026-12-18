module

public import ThreeBody.ReturnProbe

/-! TB-98. Differentiate the static inverse on five actual secants.
The columns at launch now determine the derivative of each fixed
lag between nearby visits. Extend only that identity by density. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Series Mixed
open ShiftTest.Patch (lag)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {U : Fin 5 → Z} {B : Five → Matrix5} {G : Five → Z} {V : Set M}

structure Frame (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (P : Rows5)
    (B : Five → Matrix5) (G : Five → Z) (V : Set M) : Prop where
  cut : Cut S x P
  opened : IsOpen V
  start : x ∈ V
  read : ∀ y ∈ V, G (obs P x y) = y.val
  back : ∀ y ∈ V, AnalyticAt ℝ G (obs P x y)
  field : ∀ y ∈ V, AnalyticAt ℝ B (obs P x y)
  base : B 0 = 1
  unit : ∀ y ∈ V, IsUnit (B (obs P x y))
  axes : ∀ b, Secant S x P (axis b)
  fixed : ∀ j : ℕ, S^[j] x ∈ V → fderiv ℝ (lag p h P x G j) 0 = B (obs P x (S^[j] x))

theorem Probes.patch (a : Probes p h S x P U) (m : Mesh p h S k)
    (dense : DenseRange (fun j : ℕ => S^[j] x)) :
    ∃ B G V, Frame p h S x P B G V := by
  obtain ⟨B,hol,base,hit⟩ := a.frame m dense
  obtain ⟨G,back,zero,read⟩ := a.cut.inverse_dense dense (observe_hol P x) (observe_zero P x)
    (observe_deriv P x)
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have units := hol.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (B 0) by rw [base]; exact isUnit_one))
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp (read.and ((t.eventually back.eventually_analyticAt).and
    ((t.eventually hol.eventually_analyticAt).and ((t.eventually units).and hit))))
  have dirs (b) : Secant S x P (axis b) ∧ fderiv ℝ G 0 (axis b) = U b := by
    obtain ⟨i,s,pos,near,lim⟩ := a.tangent b
    have l : Tendsto (fun n => s n • obs P x (S^[i n] x)) atTop (𝓝 (axis b)) := by
      simpa only [Function.comp_def,obs,observe,map_smul,a.axes] using!
        (P.continuous.tendsto _).comp lim
    refine ⟨⟨i,s,pos,near,l⟩,?_⟩
    have d := (hasFDerivWithinAt_univ.mpr back.differentiableAt.hasFDerivAt).lim
      (t.comp near) (Eventually.of_forall fun _ => mem_univ _) l
    apply tendsto_nhds_unique_of_eventuallyEq d lim
    filter_upwards [near.eventually read] with n hn
    simp only [Function.comp_apply,obs,hn,zero,zero_add]
  refine ⟨B,G,V,a.cut,op,mem,fun _ h => (sub h).1,fun _ h => (sub h).2.1,
    fun _ h => (sub h).2.2.1,base,fun _ h => (sub h).2.2.2.1,fun b => (dirs b).1,?_⟩
  intro j hj
  have d : DifferentiableAt ℝ (realStep p h)^[j] (G 0) := by
    rw [zero]; exact (m.hol j x).differentiableAt
  have eq : fderiv ℝ (lag p h P x G j) 0 =
      P.comp ((fderiv ℝ (samples p h j) x.val).comp (fderiv ℝ G 0)) := by
    have der := (P.hasFDerivAt.comp 0
      ((d.hasFDerivAt.comp 0 back.differentiableAt.hasFDerivAt).sub_const x.val)).fderiv
    rw [zero] at der
    exact der
  rw [eq]
  refine (assemble _).symm.trans (Eq.trans (congrArg Series.columns ?_) (assemble _))
  funext b
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,(dirs b).2]
  exact ((sub hj).2.2.2.2 j rfl b).symm

namespace Frame
variable (a : Frame p h S x P B G V) (m : Mesh p h S k)
include a m

theorem value (j : ℕ) (hy : y ∈ V) :
    lag p h P x G j (obs P x y) = obs P x (S^[j] y) := by
  simp only [lag,Function.comp_apply,a.read y hy,m.along]; rfl

theorem analytic (j : ℕ) (hy : y ∈ V) : AnalyticAt ℝ (lag p h P x G j) (obs P x y) := by
  have f : AnalyticAt ℝ (realStep p h)^[j] (G (obs P x y)) := by
    rw [a.read _ hy]; exact m.hol j y
  exact (P.analyticAt _).comp ((f.comp (a.back y hy)).sub analyticAt_const)

theorem push (j : ℕ) (hj : S^[j] x ∈ V) {z : ℕ → M} {s : ℕ → ℝ} {u : Five}
    (near : Tendsto z atTop (𝓝 x)) (lim : Tendsto (fun n => s n • obs P x (z n)) atTop (𝓝 u)) :
    Tendsto (fun n => s n • (obs P x (S^[j] (z n)) - obs P x (S^[j] x))) atTop
      (𝓝 (B (obs P x (S^[j] x)) u)) := by
  have t := (obs_cont P x).tendsto x
  have d := a.analytic m j a.start
  rw [obs_zero] at t d
  have e := (hasFDerivWithinAt_univ.mpr d.differentiableAt.hasFDerivAt).lim
    (t.comp near) (Eventually.of_forall fun _ => mem_univ _) lim
  rw [a.fixed j hj] at e
  refine e.congr' ?_
  filter_upwards [near.eventually (a.opened.mem_nhds a.start)] with n hn
  have base := a.value m j a.start
  rw [obs_zero] at base
  simp only [Function.comp_apply,zero_add,base,a.value m j hn]

theorem compose (j l : ℕ) (hy : S^[l] x ∈ V) (hz : S^[j] (S^[l] x) ∈ V) :
    (fderiv ℝ (lag p h P x G j) (obs P x (S^[l] x))).comp (B (obs P x (S^[l] x))) =
      B (obs P x (S^[j] (S^[l] x))) := by
  rw [← Function.iterate_add_apply] at hz ⊢
  refine (assemble _).symm.trans (Eq.trans (congrArg Series.columns ?_) (assemble _))
  funext b
  obtain ⟨i,s,_,near,lim⟩ := a.axes b
  have t := ((m.cont.iterate l).tendsto _).comp near
  have d := strict (a.analytic m j hy).hasStrictFDerivAt
    (((obs_cont P x).tendsto _).comp t) tendsto_const_nhds (a.push m l hy near lim)
  apply tendsto_nhds_unique_of_eventuallyEq d (a.push m _ hz near lim)
  filter_upwards [t.eventually (a.opened.mem_nhds hy)] with n hn
  change S^[l] (S^[i n] x) ∈ V at hn
  simp only [Function.comp_apply,a.value m j hy,a.value m j hn,Function.iterate_add_apply]

theorem transfer (dense : DenseRange (fun j : ℕ => S^[j] x)) (j : ℕ)
    (hy : y ∈ V) (hz : S^[j] y ∈ V) (w : Five) :
    fderiv ℝ (lag p h P x G j) (obs P x y) w =
      B (obs P x (S^[j] y)) (dual B (obs P x y) w) := by
  have left : ContinuousAt (fun z => (fderiv ℝ (lag p h P x G j) (obs P x z)).comp
      (B (obs P x z))) y :=
    ((a.analytic m j hy).fderiv.continuousAt.comp (obs_cont P x).continuousAt).clm_comp
      ((a.field y hy).continuousAt.comp (obs_cont P x).continuousAt)
  have right : ContinuousAt (fun z => B (obs P x (S^[j] z))) y :=
    (a.field _ hz).continuousAt.comp (f := obs P x ∘ S^[j])
      ((obs_cont P x).comp (m.cont.iterate j)).continuousAt
  obtain ⟨r,t⟩ := visit_limit dense y
  have eq := tendsto_nhds_unique_of_eventuallyEq (left.tendsto.comp t) (right.tendsto.comp t)
  have h := eq (by
    filter_upwards [t.eventually (a.opened.mem_nhds hy),
      ((m.cont.iterate j).tendsto y |>.comp t).eventually (a.opened.mem_nhds hz)] with n e f
    exact a.compose m j (r n) e f)
  simpa only [ContinuousLinearMap.comp_apply,undo_right (a.unit y hy)] using
    DFunLike.congr_fun h (dual B (obs P x y) w)

end Frame
end ThreeBody.ReturnRows
