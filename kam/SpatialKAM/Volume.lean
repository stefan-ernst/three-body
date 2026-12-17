module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Transport of a positive set between two presentations of the same dimension. -/

public section
open MeasureTheory MeasureTheory.Measure Set
namespace SpatialKAM

theorem chart_volume {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {s : Set E} {f : E → F} (hs : MeasurableSet s) (hp : 0 < volume s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hr : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))
    (hi : InjOn f s) : 0 < volume (f '' s) := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hdim
  let g := e.symm ∘ f
  have hg : ∀ x ∈ s, DifferentiableAt ℝ g x :=
    fun x hx => e.symm.toContinuousLinearMap.differentiableAt.comp x (hd x hx)
  have hpos : 0 < volume (g '' s) := by
    refine lt_of_lt_of_le ?_ (lintegral_abs_det_fderiv_le_addHaar_image volume hs
      (fun x hx => (hg x hx).hasFDerivAt.hasFDerivWithinAt) (e.symm.injective.injOn.comp hi
        (mapsTo_univ _ _)))
    have hm : Measurable fun x => ENNReal.ofReal |(fderiv ℝ g x).det| :=
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g))).ennreal_ofReal
    rw [setLIntegral_pos_iff hm]
    refine hp.trans_le (measure_mono fun x hx => ⟨?_, hx⟩)
    have h : Function.Injective (fderiv ℝ g x) := by
      rw [show fderiv ℝ g x = e.symm.toContinuousLinearMap.comp (fderiv ℝ f x) from
        (e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hd x hx).hasFDerivAt).fderiv]
      exact e.symm.injective.comp (hr x hx)
    have hdet : (fderiv ℝ g x).det ≠ 0 := fun he =>
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot.mpr h)
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  have hm : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hsub : g '' s ⊆ e ⁻¹' (f '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [g] using mem_image_of_mem f hx
  have hv := hpos.trans_le ((measure_mono hsub).trans
    (Measure.le_map_apply e.continuous.measurable.aemeasurable _))
  exact pos_of_ne_zero fun h =>
    hv.ne' (Measure.absolutelyContinuous_isAddHaarMeasure _ volume h)

end SpatialKAM
