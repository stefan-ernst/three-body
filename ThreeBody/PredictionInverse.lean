module

public import ThreeBody.PredictionNormal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv

/-! TB-73. Complexify the static coordinates. The derivative on
real directions determines the full square complex derivative. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology Set
open Chart (CZ)

def includeFrame (v : RealFrame) : Frame :=
  (Chart.embed v.1,Chart.embed v.2.1,Chart.embed v.2.2)

private theorem dual_zero {ι : Type} {u v : ι → ℝ}
    (e : Chart.embed u + Complex.I • Chart.embed v = 0) : u = 0 ∧ v = 0 := by
  constructor <;> funext i
  · simpa [smul_eq_mul] using congrArg Complex.re (congrFun e i)
  · simpa [smul_eq_mul] using congrArg Complex.im (congrFun e i)

theorem frame_rank {D : CZ →L[ℂ] Frame} {d : Z →L[ℝ] RealFrame}
    (rank : Function.Injective d) (real : ∀ u, D (Chart.embed u) = includeFrame (d u)) :
    Function.Injective D := by
  suffices h : ∀ w, D w = 0 → w = 0 by
    exact fun u v e => sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
  intro w hw
  let u := fun i => (w i).re
  let v := fun i => (w i).im
  have split : w = Chart.embed u + Complex.I • Chart.embed v := by
    funext i; simp [u,v,smul_eq_mul,mul_comm Complex.I]
  rw [split,map_add,map_smul,real,real] at hw
  have h₁ := dual_zero (u := (d u).1) (v := (d v).1) (congrArg Prod.fst hw)
  have h₂ := dual_zero (u := (d u).2.1) (v := (d v).2.1) (congrArg (fun x : Frame => x.2.1) hw)
  have h₃ := dual_zero (u := (d u).2.2) (v := (d v).2.2) (congrArg (fun x : Frame => x.2.2) hw)
  have hu : d u = 0 := Prod.ext h₁.1 (Prod.ext h₂.1 h₃.1)
  have hv : d v = 0 := Prod.ext h₁.2 (Prod.ext h₂.2 h₃.2)
  have zero : Chart.embed (0:Z) = 0 := by funext i; simp
  rw [split,rank (hu.trans (map_zero d).symm),rank (hv.trans (map_zero d).symm),zero]
  simp

theorem complex_inverse {P : CZ → Frame} {x : CZ}
    (hol : AnalyticAt ℂ P x) (rank : Function.Injective (fderiv ℂ P x))
    (zero : P x = 0) :
    ∃ D : Frame → CZ, AnalyticAt ℂ D 0 ∧
      (∀ᶠ z in 𝓝 x, D (P z) = z) ∧ ∀ᶠ z in 𝓝 0, P (D z) = z := by
  have dim : Module.finrank ℂ CZ = Module.finrank ℂ Frame := by
    simp [CZ,Coord,BlockArc.Physical,Body,Frame,Sliding,Middle,Offset,
      Module.finrank_prod]
  let e := ((fderiv ℂ P x).toLinearMap.linearEquivOfInjective rank dim).toContinuousLinearEquiv
  have der : HasStrictFDerivAt P e.toContinuousLinearMap x := hol.hasStrictFDerivAt
  let T := der.toOpenPartialHomeomorph P
  obtain ⟨p,hp⟩ := hol
  have first : p 1 = (continuousMultilinearCurryFin1 ℂ CZ Frame).symm e := by
    apply (continuousMultilinearCurryFin1 ℂ CZ Frame).eq_symm_apply.mpr
    exact hp.hasFDerivAt.unique der.hasFDerivAt
  have inv : AnalyticAt ℂ T.symm (P x) :=
    (T.hasFPowerSeriesAt_symm der.mem_toOpenPartialHomeomorph_source hp first).analyticAt
  rw [← zero]
  exact ⟨T.symm,inv,der.eventually_left_inverse,der.eventually_right_inverse⟩

end ThreeBody.PredictionTarget
