module

public import SpatialKAM.Spectrum
import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.CrossJet.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! First-harmonic selection for the inclination Hessian. The Laplace
coefficient used by LeanPool is the normalized mean, not twice the mean. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Real
open SecularForm (cvec sep2 laplaceDef)

def circleKernel (a b : ℝ) (u : Node) (s t : ℝ) :=
  project u (cvec s) * project u (cvec t) * ((√(sep2 a b (s - t)))^3)⁻¹

private theorem kernel_continuous {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : Node) :
    Continuous (Function.uncurry (circleKernel a b u)) := by
  have hp : Continuous (fun s => project u (cvec s)) := by simp [project, cvec]; fun_prop
  exact ((hp.comp continuous_fst).mul (hp.comp continuous_snd)).mul
    ((((SecularForm.continuous_sep2 a b).comp (continuous_fst.sub continuous_snd)).sqrt.pow 3).inv₀
      fun _ => pow_ne_zero 3 (sqrt_pos.mpr (SecularForm.sep2_pos ha hab _)).ne')

private theorem diagonal_integral (a b : ℝ) (u : Node) (θ : ℝ) :
    ∫ s in (0 : ℝ)..2 * π, circleKernel a b u s (s - θ) =
      π * sq u * (cos θ * ((√(sep2 a b θ))^3)⁻¹) := by
  let A := u.1 * cos θ - u.2 * sin θ
  let B := u.1 * sin θ + u.2 * cos θ
  have he (s : ℝ) : circleKernel a b u s (s - θ) =
      (u.1 * A * cos s ^ 2 + (u.1 * B + u.2 * A) * (cos s * sin s) + u.2 * B * sin s ^ 2) *
        ((√(sep2 a b θ))^3)⁻¹ := by
    simp [circleKernel, project, cvec, cos_sub, sin_sub, A, B]
    exact Or.inl (by ring)
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, SecularForm.quad_integral]
  unfold A B sq
  ring

private theorem reduce (G : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry G))
    (hp : ∀ s, Function.Periodic (G s) (2 * π)) :
    ∫ t in SecularForm.cell 2, G (t 0) (t 1) =
      ∫ θ in (0 : ℝ)..2 * π, ∫ s in (0 : ℝ)..2 * π, G s (s - θ) := by
  have hg : Continuous (fun t : Fast => G (t 0) (t 1)) :=
    hc.comp (f := fun t : Fast => (t 0, t 1)) ((continuous_apply 0).prodMk (continuous_apply 1))
  rw [SecularForm.integral_cell_two hg.continuousOn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact SecularForm.torus_reduce hc hp

private theorem first_mode {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ θ in (0 : ℝ)..2 * π, cos θ * ((√(sep2 a b θ))^3)⁻¹ =
      (b ^ 3)⁻¹ * ((2 * π) * laplaceDef (3/2) 1 (a/b)) := by
  unfold laplaceDef
  rw [mul_inv_cancel_left₀ (by positivity : (2 * π) ≠ 0), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [SecularForm.inv_cube_sep2 ha hab, Int.cast_one, one_mul]
  ring

private theorem kernel_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : Node) :
    ∫ t in SecularForm.cell 2, circleKernel a b u (t 0) (t 1) =
      π * sq u * ((b ^ 3)⁻¹ * ((2 * π) * laplaceDef (3/2) 1 (a/b))) := by
  have hc := kernel_continuous ha hab u
  have hp (s : ℝ) : Function.Periodic (circleKernel a b u s) (2 * π) := by
    intro t
    simp [circleKernel, cvec, sep2, ← sub_sub]
  rw [reduce _ hc hp]
  simp_rw [diagonal_integral]
  rw [intervalIntegral.integral_const_mul, first_mode ha hab]

theorem circle_average {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : Node) :
    SecularForm.avg (fun t : Fast => circleKernel a b u (t 0) (t 1)) =
      action u * (b ^ 3)⁻¹ * laplaceDef (3/2) 1 (a/b) := by
  unfold SecularForm.avg
  simp only [kernel_integral ha hab u, smul_eq_mul]
  norm_num [action]
  field_simp

/-- The coefficient of the inclination action is minus the trace in
oscillator units. -/
theorem vertical_trace {I : Fast} (hI : ∀ i, 0 < I i)
    (ha : unitPlanets.axes I ∈ p11cAxes) :
    relativeCoeff (I 0) (I 1) 0 * (I 0 ^ 2 * I 1 ^ 2) * ((I 1 ^ 2) ^ 3)⁻¹ *
      laplaceDef (3/2) 1 (I 0 ^ 2 / I 1 ^ 2) = frequencies I 2 := by
  have ht := (p11c_sigma_sum_prod _ unit_valid ha).1
  change _ = - (2 * p11cSigma unitPlanets (unitPlanets.axes I) 0) -
    2 * p11cSigma unitPlanets (unitPlanets.axes I) 1
  rw [show ∀ x y : ℝ, -(2*x) - 2*y = -2*(x+y) by intros; ring, ht]
  unfold p11cQ
  rw [p11cB_actions_axes _ unit_valid hI]
  simp [relativeCoeff, action, sq, unitPlanets, PlanarData.axes, PlanarData.kappa,
    p11c_laplace_eq_laplace_def]
  have h0 := hI 0
  have h1 := hI 1
  field_simp
  ring

end SpatialKAM.RPS
