module

public import ThreeBody.PredictionTorque
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73. The kernel of the complex offset derivative is spanned
by the actual real launch derivatives, without a reality assumption
on the remaining chart coordinates. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology
open Chart (CZ)

def embedL : Z →L[ℝ] CZ :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℝ) i)

def launchD (x u : Z) := Chart.embed (fderiv ℝ liftState x u)

variable {x : Z}

theorem launchD_line (a : Regular x) (u : Z) :
    HasDerivAt (fun r : ℝ => Chart.embed (liftState (x+r • u))) (launchD x u) 0 := by
  have d := (a.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (launch_line u x 0).snd (by simp)
  exact embedL.hasFDerivAt.comp_hasDerivAt 0 d

theorem launchD_coord (a : Regular x) (u : Z) (i : BlockArc.Physical) :
    launchD x u (.inl i) = Chart.embed u (.inl i) := by
  have d := hasDerivAt_pi.mp (launchD_line a u) (.inl i)
  have e := (hasDerivAt_pi.mp (launch_line u x 0).snd (.inl i)).ofReal_comp
  rcases i with (⟨i,k⟩|⟨i,k⟩) <;> exact d.unique e

theorem bias_vertical {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {z w : Coord → 𝕜} (ne : ∀ e, z (.inr e) ≠ 0)
    (zero : ∀ i, w (.inl i) = 0) (ker : fderiv 𝕜 bias z w = 0) : w = 0 := by
  have line : HasDerivAt (fun r : 𝕜 => z+r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:𝕜)).smul_const w).const_add z
  have d := (bias_analytic ne).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  rw [ker] at d
  funext i
  rcases i with i|e
  · exact zero i
  have c : HasDerivAt (fun r : 𝕜 => squareGap (z+r • w) e) 0 0 := by
    simpa [squareGap,pos,zero] using hasDerivAt_const (0:𝕜) (squareGap z e)
  have der := (hasDerivAt_pi.mp line (.inr e)).pow 2
  have h := ((der.inv (by simpa using pow_ne_zero 2 (ne e))).sub c).unique
    (hasDerivAt_pi.mp d e)
  simpa [ne] using h

theorem launch_span (a : Regular x) (fix : liftState x = x)
    (ne : ∀ e, x (.inr e) ≠ 0) (w : CZ)
    (ker : fderiv ℂ bias (Chart.embed x) w = 0) :
    ∃ u v : Z, w = launchD x u + Complex.I • launchD x v := by
  let u : Z := fun i => (w i).re
  let v : Z := fun i => (w i).im
  have hn : ∀ e, Chart.embed x (.inr e) ≠ 0 := by simpa
  have tangent (p : Z) : fderiv ℂ bias (Chart.embed x) (launchD x p) = 0 := by
    have d := ((bias_hol hn).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
      0 (launchD_line a p) (by simp [fix])
    apply d.unique
    apply (hasDerivAt_const (0:ℝ) (0:Offset)).congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by
      funext i; simp [embed_bias,liftState,graph_bias]
  refine ⟨u,v,sub_eq_zero.mp (bias_vertical hn ?_ ?_)⟩
  · intro i
    simp [launchD_coord a,u,v,smul_eq_mul,mul_comm Complex.I]
  · rw [map_sub,map_add,map_smul,ker,tangent,tangent]
    simp

end ThreeBody.PredictionTarget
