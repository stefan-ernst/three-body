module

public import ThreeBody.PredictionInverse
import Mathlib.Analysis.Complex.RealDeriv

/-! TB-73. A two-sided complex germ from the static real rows. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology Set
open Chart (CZ)

abbrev Reader := ((Slide → ℝ) × Vec 3) → Ten

def Readable (m : Body → ℚ) (G : Slide → Z) (read : Reader) (B : RowField) : Prop :=
  ∀ᶠ y in 𝓝 (0:Slide), ∀ u : Z,
    B y (fderiv ℝ liftState (G y) u) = read (stamp m G y u)

def RowCriterion (μ : ℚ) (K : Five → Relative) : Prop :=
  ∃ read : Reader, ∀ t, ∃ B : RowField, SectionRows (sheet μ K t) B ∧
    Readable (masses μ) (sheet μ K t) read B

structure LocalCoordinates (m : Body → ℚ) (G : Slide → Z) (read : Reader)
    (D : Frame → CZ) (P : CZ → Frame) : Prop where
  chart : AnalyticAt ℂ D 0
  inverse : AnalyticAt ℂ P (Chart.embed (G 0))
  zero : P (Chart.embed (G 0)) = 0
  left : ∀ᶠ z in 𝓝 (0:Frame), P (D z) = z
  right : ∀ᶠ z in 𝓝 (Chart.embed (G 0)), D (P z) = z
  ground : ∀ᶠ y in 𝓝 (0:Slide), D (layer (Chart.embed y)) = Chart.embed (G y)
  cal : ∀ᶠ z in 𝓝 (G 0), (P (Chart.embed z)).2.2 = Chart.embed (bias z)
  row : ∀ᶠ y in 𝓝 (0:Slide), ∀ u : Z,
    (fderiv ℂ P (Chart.embed (G y)) (launchD (G y) u)).2.1 = Chart.embed (read (stamp m G y u))

private theorem include_line {f : Z → RealFrame} {P : CZ → Frame} {x : Z}
    (d : DifferentiableAt ℝ f x) (h : AnalyticAt ℂ P (Chart.embed x))
    (real : ∀ᶠ z in 𝓝 x, P (Chart.embed z) = includeFrame (f z)) (v : Z) :
    fderiv ℂ P (Chart.embed x) (Chart.embed v) = includeFrame (fderiv ℝ f x v) := by
  have l := (launch_line v x 0).snd
  have e := embedL.hasFDerivAt.comp_hasDerivAt 0 l
  have r := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 e (by change Chart.embed x = Chart.embed (x + (0:ℝ) • v); simp)
  have s := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
  have near : Tendsto (fun r : ℝ => x+r • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x+r • v) by fun_prop).tendsto 0
  apply r.unique
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => includeFrame (f (x+t • v)))
    ?_ (near.eventually real)
  exact (hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp s.fst i).ofReal_comp).prodMk
    ((hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp s.snd.fst i).ofReal_comp).prodMk
      (hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp s.snd.snd i).ofReal_comp))

theorem SectionRows.germChart {m : Body → ℚ} {G : Slide → Z} {read : Reader} {B : RowField}
    (s : SectionRows G B) (r : Readable m G read B) (fixed : ∀ᶠ y in 𝓝 0, liftState (G y) = G y) :
    ∃ D P, LocalCoordinates m G read D P := by
  obtain ⟨q,a,b,rank,inv⟩ := s.real
  obtain ⟨Q,hq,eq⟩ := extend_real a
  obtain ⟨N,hn,en⟩ := extend_real b
  let P := fun z : CZ => (Q z,N z,bias z)
  let f := coordinates G B q
  let x := G 0
  have hf : AnalyticAt ℝ f x := a.prod (b.prod (bias_analytic s.clear))
  have hp : AnalyticAt ℂ P (Chart.embed x) :=
    hq.prod (hn.prod (bias_hol (by simpa using s.clear)))
  have real : ∀ᶠ z in 𝓝 x, P (Chart.embed z) = includeFrame (f z) := by
    filter_upwards [eq,en] with z e₁ e₂
    simp only [P,e₁,e₂,embed_bias,includeFrame,f,coordinates]
  have onSheet : ∀ᶠ y in 𝓝 (0:Slide), P (Chart.embed (G y)) = layer (Chart.embed y) := by
    filter_upwards [s.sheet.continuousAt.eventually real,inv,fixed] with y e hy fix
    have zb : bias (G y) = 0 := by
      rw [← fix]; exact funext (graph_bias _ _)
    have zero {ι : Type} : Chart.embed (0:ι → ℝ) = 0 := by funext i; simp
    rw [e]
    simp [includeFrame,f,coordinates,normal,hy.1,zb,zero,layer]
  have z : P (Chart.embed x) = 0 := by
    have zz : Chart.embed (0:Slide) = 0 := by funext i; simp
    simpa only [zz,map_zero] using onSheet.self_of_nhds
  obtain ⟨D,hd,right,left⟩ := complex_inverse hp
    (frame_rank rank (include_line hf.differentiableAt hp real)) z
  have cont : ContinuousAt (fun y => Chart.embed (G y)) 0 :=
    embedL.continuous.continuousAt.comp s.sheet.continuousAt
  refine ⟨D,P,hd,hp,z,left,right,?_,Eventually.of_forall fun z => ?_,?_⟩
  · filter_upwards [cont.eventually right,onSheet] with y h e
    exact (congrArg D e.symm).trans h
  · exact embed_bias z
  · have he : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, P (Chart.embed z) = includeFrame (f z) :=
      real.eventually_nhds
    filter_upwards [cont.eventually hp.eventually_analyticAt,s.sheet.continuousAt.eventually he,
      s.sheet.continuousAt.eventually hf.eventually_analyticAt,inv,r] with y hol re an hy ry
    intro u
    have der := include_line an.differentiableAt hol re (fderiv ℝ liftState (G y) u)
    have mid := an.differentiableAt.hasFDerivAt.snd.fst.unique hy.2
    rw [launchD,der,← ry]
    exact congrArg Chart.embed (DFunLike.congr_fun mid _)

theorem SectionRows.localChart {m : Body → ℚ} {G : Slide → Z} {read : Reader} {B : RowField}
    (s : SectionRows G B) (r : Readable m G read B) (fixed : ∀ y, liftState (G y) = G y) :
    ∃ D P, LocalCoordinates m G read D P :=
  s.germChart r (Eventually.of_forall fixed)

end ThreeBody.PredictionTarget
