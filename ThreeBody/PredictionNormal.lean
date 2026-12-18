module

public import ThreeBody.PredictionStamp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! TB-73. Prescribe the normal derivative on the whole sliding
sheet, using a local phase readout and a moving linear row. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology Set

abbrev Ten := Fin 10 → ℝ
abbrev RealFrame := Slide × Ten × Vec 3
abbrev RowField := Slide → Z →L[ℝ] Ten

def normal (G : Slide → Z) (B : RowField) (q : Z → Slide) (x : Z) :=
  B (q x) (x - G (q x))

def coordinates (G : Slide → Z) (B : RowField) (q : Z → Slide) (x : Z) : RealFrame :=
  (q x,normal G B q x,bias x)

structure SectionRows (G : Slide → Z) (B : RowField) : Prop where
  sheet : AnalyticAt ℝ G 0
  rank : Function.Injective (fderiv ℝ G 0)
  clear : ∀ e, G 0 (.inr e) ≠ 0
  rows : AnalyticAt ℝ B 0
  kill : ∀ᶠ y in 𝓝 (0:Slide), ∀ b, B y (fderiv ℝ G y b) = 0
  kernel : ∀ v, B 0 v = 0 → fderiv ℝ bias (G 0) v = 0 → ∃ b, fderiv ℝ G 0 b = v

variable {G : Slide → Z} {B : RowField} {q : Z → Slide}

theorem normal_analytic {y : Slide} (g : AnalyticAt ℝ G y) (r : AnalyticAt ℝ B y)
    (a : AnalyticAt ℝ q (G y)) (e : q (G y) = y) :
    AnalyticAt ℝ (normal G B q) (G y) := by
  have b : AnalyticAt ℝ B (q (G y)) := e.symm ▸ r
  have f : AnalyticAt ℝ G (q (G y)) := e.symm ▸ g
  exact ((ContinuousLinearMap.id ℝ (Z →L[ℝ] Ten)).analyticAt_bilinear _).comp
    (f := fun x => (B (q x),x - G (q x))) ((b.comp a).prod (analyticAt_id.sub (f.comp a)))

theorem normal_derivative {y : Slide} (g : AnalyticAt ℝ G y) (r : AnalyticAt ℝ B y)
    (a : AnalyticAt ℝ q (G y)) (e : q (G y) = y)
    (kill : ∀ b, B y (fderiv ℝ G y b) = 0) :
    HasFDerivAt (normal G B q) (B y) (G y) := by
  have b : AnalyticAt ℝ B (q (G y)) := by rwa [e]
  have f : AnalyticAt ℝ G (q (G y)) := by rwa [e]
  have d := a.differentiableAt.hasFDerivAt
  have h := (b.differentiableAt.hasFDerivAt.comp _ d).clm_apply
    ((hasFDerivAt_id (𝕜 := ℝ) (G y)).sub (f.differentiableAt.hasFDerivAt.comp _ d))
  convert! h using 1
  ext v
  simp [e,kill]

theorem SectionRows.real (s : SectionRows G B) :
    ∃ q : Z → Slide, AnalyticAt ℝ q (G 0) ∧ AnalyticAt ℝ (normal G B q) (G 0) ∧
      Function.Injective (fderiv ℝ (coordinates G B q) (G 0)) ∧
      ∀ᶠ y in 𝓝 (0:Slide), q (G y) = y ∧ HasFDerivAt (normal G B q) (B y) (G y) := by
  obtain ⟨q,a,left⟩ := immersion_readout s.sheet s.rank
  have e := left.self_of_nhds
  refine ⟨q,a,normal_analytic s.sheet s.rows a e,?_,?_⟩
  · have d := a.differentiableAt.hasFDerivAt
    have first := d.comp 0 s.sheet.differentiableAt.hasFDerivAt
    have iden := first.unique ((hasFDerivAt_id (𝕜 := ℝ) (0:Slide)).congr_of_eventuallyEq left)
    have mid := normal_derivative s.sheet s.rows a e s.kill.self_of_nhds
    have all : HasFDerivAt (coordinates G B q) _ (G 0) :=
      d.prodMk (mid.prodMk (bias_analytic s.clear).differentiableAt.hasFDerivAt)
    rw [all.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨b,rfl⟩ := s.kernel v (congrArg (fun x : RealFrame => x.2.1) hv)
      (congrArg (fun x : RealFrame => x.2.2) hv)
    have hb : b = 0 := (DFunLike.congr_fun iden b).symm.trans (congrArg Prod.fst hv)
    rw [hb,map_zero]
  · filter_upwards [left,s.sheet.eventually_analyticAt,s.rows.eventually_analyticAt,
      s.sheet.continuousAt.eventually a.eventually_analyticAt,s.kill] with y hy hg hr ha hk
    exact ⟨hy,normal_derivative hg hr ha hy hk⟩

end ThreeBody.PredictionTarget
