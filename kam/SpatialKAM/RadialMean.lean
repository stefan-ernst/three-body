module

public import SpatialKAM.UnitOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two one-body radial means needed on the limiting axes. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary KAM.Kepler Real Filter
open scoped Topology ContDiff

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u + g u) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_add]

theorem avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun u => c * f u) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

theorem avg_sq : avg (fun F => cos F ^ 2) = 1/2 := by
  unfold avg
  simp
  field_simp

private theorem radial (f : Fast → ℝ) (c : ℝ) (R : ℝ → ℝ → ℝ)
    (hc : ∀ x, |x| < 1 → Continuous fun F => f (coord x F))
    (hr : ∀ x, |x| < 1 → Continuous (R x))
    (ha : ∀ F, AnalyticAt ℝ (Function.uncurry R) (0,F))
    (h0 : ∀ F, R 0 F = 3 * cos F ^ 2)
    (he : ∀ x, |x| < 1 → ∀ F, f (coord x F) * jac x F =
      1 + c * ecc x * cos F + x^2 * R x F) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 3/2 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), avg (fun u => f (point x u)) = 1 + x^2 * g x := by
  refine ⟨fun x => avg (R x), ?_, ?_, ?_⟩
  · have h := analytic_mean (x := (0 : ℝ)) (f := fun y : ℝ × Fast => R y.1 (y.2 0))
      (fun φ _ => (ha (φ 0)).comp_of_eq (f := fun y : ℝ × Fast => (y.1, y.2 0))
        (analyticAt_fst.prod ((analyticAt_pi_iff.mp analyticAt_snd) 0)) rfl)
    simpa only [SecularForm.avg_one, avg] using h
  · change avg (R 0) = 3/2
    rw [funext h0, avg_mul, avg_sq]; norm_num
  · filter_upwards [small] with x hx
    rw [substitute hx f (hc x hx), funext (he x hx),
      avg_add (f := fun F => 1 + c * ecc x * cos F) (g := fun F => x^2 * R x F)
        (by fun_prop) (continuous_const.mul (hr x hx)),
      avg_add (f := fun _ => 1) (g := fun F => c * ecc x * cos F) continuous_const (by fun_prop),
      avg_mul, avg_mul]
    have hz : avg cos = 0 := by simp [avg]
    rw [hz, mul_zero, add_zero, show avg (fun _ => 1) = 1 from SecularForm.mean_one]

private theorem ecc_sq {x : ℝ} (hx : |x| < 1) : ecc x ^ 2 = x^2 * (1 - x^2/4) := by
  rw [(facts hx).2.1, K]; ring

private theorem ecc_smooth (F : ℝ) :
    ContDiffAt ℝ ω (fun y : ℝ × ℝ => ecc y.1) (0,F) := by
  unfold ecc
  exact ((ContDiffAt.sqrt (by fun_prop) (by norm_num)).mul contDiffAt_fst)

theorem inner_radial :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 3/2 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), avg (fun u => planeSq (point x u)) = 1 + x^2 * g x := by
  let R := fun x F => (1 - x^2/4) * (3 - ecc x * cos F) * cos F ^ 2
  refine radial planeSq (-3) R ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [← planeLength_sq, coord_length hx, jac]; fun_prop
  · intro x _; unfold R; fun_prop
  · intro F
    have he := ecc_smooth F
    apply ContDiffAt.analyticAt
    simp only [R]
    fun_prop
  · intro F; norm_num [R, ecc]
  · intro x hx F
    rw [← planeLength_sq, coord_length hx]
    unfold R jac
    linear_combination (3 - ecc x * cos F) * cos F ^ 2 * ecc_sq hx

theorem outer_radial :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 3/2 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), avg (fun u => 1 / planeLength (point x u)^3) = 1 + x^2 * g x := by
  let R := fun x F => (1 - x^2/4) * (3 - 2 * ecc x * cos F) * cos F ^ 2 / jac x F ^ 2
  refine radial (fun v => 1 / planeLength v ^ 3) 2 R ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coord_length hx]
    exact continuous_const.div (by unfold jac; fun_prop) fun F => pow_ne_zero _ (jac_pos hx F).ne'
  · intro x hx
    exact Continuous.div (by fun_prop) (by unfold jac; fun_prop)
      fun F => pow_ne_zero _ (jac_pos hx F).ne'
  · intro F
    have he := ecc_smooth F
    apply ContDiffAt.analyticAt
    simp only [R, jac]
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (by norm_num [ecc])
  · intro F; norm_num [R, ecc, jac]
  · intro x hx F
    rw [coord_length hx]
    have hj := jac_pos hx F
    unfold R
    field_simp
    unfold jac
    linear_combination 4 * (3 - 2 * ecc x * cos F) * cos F ^ 2 * ecc_sq hx

end SpatialKAM.RPS.Mixed
