module

public import SpatialKAM.AxialGram
public import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.DiagonalJet.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unit-axis positions on a real eccentricity ray. The inverse-cube
vector has zero mean in mean longitude, exactly (dipole cancellation). -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary KAM.Kepler Real Set Filter
open scoped Topology ContDiff

def K (x : ℝ) := 1 - x^2/2
def ecc (x : ℝ) := √(1 - x^2/4) * x
def jac (x F : ℝ) := 1 - ecc x * cos F
def coord (x F : ℝ) : Fast := ![cos F - ecc x, K x * sin F]
def point (x u : ℝ) := (poincare 1 1 (![u,x], ![1,0])).1
def anomaly (x u : ℝ) := keplerLong u ![ecc x,0]
def avg (f : ℝ → ℝ) := (2 * π)⁻¹ * ∫ s in (0:ℝ)..2 * π, f s

variable {x : ℝ}

theorem small : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 :=
  continuousAt_id.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))

theorem domain (hx : |x| < 1) (u : ℝ) : (![u,x], ![1,0]) ∈ poincareDom := by
  simp [poincareDom, poincareGamma]
  nlinarith [abs_lt.mp hx]

theorem facts (hx : |x| < 1) :
    0 < K x ∧ ecc x ^ 2 = 1 - K x ^ 2 ∧ |ecc x| < 1 := by
  have he : ecc x ^ 2 = 1 - K x ^ 2 := by
    rw [ecc, mul_pow, sq_sqrt (by nlinarith [abs_lt.mp hx] : 0 ≤ 1 - x^2/4), K]
    ring
  have hk : 0 < K x := by unfold K; nlinarith [abs_lt.mp hx]
  exact ⟨hk,he, by rw [abs_lt]; constructor <;> nlinarith [sq_pos_of_pos hk]⟩

theorem jac_pos (hx : |x| < 1) (F : ℝ) : 0 < jac x F := by
  have he : |ecc x * cos F| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one F)).trans_lt (facts hx).2.2
  exact sub_pos.mpr (abs_lt.mp he).2

theorem coord_length (hx : |x| < 1) (F : ℝ) :
    planeLength (coord x F) = jac x F := by
  have he : planeSq (coord x F) = jac x F ^ 2 := by
    simp only [planeSq_fin2, coord, Matrix.cons_val_zero, Matrix.cons_val_one, jac]
    linear_combination (K x)^2 * sin_sq_add_cos_sq F +
      (1 - cos F ^ 2) * (facts hx).2.1
  rw [planeLength, he, sqrt_sq (jac_pos hx F).le]

theorem position (hx : |x| < 1) (u : ℝ) : point x u = coord x (anomaly x u) := by
  have hv : poincareV (![u,x], ![1,0]) = ![ecc x,0] := by
    ext i; fin_cases i <;> simp [poincareV, poincareGamma, ecc]
    left; congr 1; ring
  have hk : poincareK (![u,x], ![1,0]) = K x := by simp [poincareK, poincareGamma, K]
  have hh := (facts hx).1
  have he (c : ℝ) : K x * c - ecc x + ecc x * c / (1 + K x) * ecc x = c - ecc x := by
    field_simp
    have := (facts hx).2.1
    grind
  simp only [point, poincare, poincareF, hv, hk, Matrix.cons_val_zero, one_pow, one_mul,
    div_one, one_smul, anomaly]
  ext i; fin_cases i <;> simp [planeDot_fin2, orbitalUnit, coord, he]

theorem continuous_point (hx : |x| < 1) : Continuous (point x) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hg : Continuous (fun v : ℝ => (![v,x], (![1,0] : Fast))) :=
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).prodMk continuous_const
  exact ((analyticOnNhd_poincare (m := 1) (κ := 1) _ (domain hx u)).continuousAt.comp
    (f := fun v => (![v,x], ![1,0])) hg.continuousAt).fst

theorem point_pos (hx : |x| < 1) (u : ℝ) : 0 < planeLength (point x u) := by
  rw [position hx, coord_length hx]
  exact jac_pos hx _

theorem circular (u : ℝ) : point 0 u = SecularForm.cvec u := by
  rw [point, SecularForm.poincare_circle_fst one_pos one_pos one_pos]
  simp
  rfl

theorem substitute (hx : |x| < 1) (f : Fast → ℝ)
    (hc : Continuous (fun F => f (coord x F))) :
    avg (fun u => f (point x u)) = avg (fun F => f (coord x F) * jac x F) := by
  have hv : planeLength ![ecc x,0] < 1 := by
    simpa [planeLength, planeSq_fin2, sqrt_sq_eq_abs] using (facts hx).2.2
  have hp : Function.Periodic (fun F => f (coord x F)) (2 * π) := by
    intro F; simp [coord]
  have he (F : ℝ) : keplerJac ![ecc x,0] F = jac x F := by
    simp [keplerJac, jac, planeDot_fin2, orbitalUnit]
  unfold avg
  simp_rw [position hx]
  unfold anomaly
  rw [SecularForm.integral_keplerLong_comp hv hc hp]
  simp_rw [he]

theorem acceleration (hx : |x| < 1) (i : Fin 2) :
    avg (fun u => point x u i / planeLength (point x u)^3) = 0 := by
  have hj : Continuous (jac x) := by unfold jac; fun_prop
  have hc : Continuous (fun F => coord x F i) := by fin_cases i <;> simp [coord] <;> fun_prop
  rw [substitute hx (fun v => v i / planeLength v ^ 3) (by
    simp only [coord_length hx]
    exact hc.div (hj.pow 3) fun F => pow_ne_zero _ (jac_pos hx F).ne')]
  let P := fun F => (![sin F, -K x * cos F] : Fast) i / jac x F
  have hp (F : ℝ) : HasDerivAt P (coord x F i / jac x F ^ 3 * jac x F) F := by
    have hd : HasDerivAt (jac x) (0 - ecc x * -sin F) F :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_cos F).const_mul _)
    have hn := (jac_pos hx F).ne'
    fin_cases i
    · refine ((hasDerivAt_sin F).div hd hn).congr_deriv ?_
      simp [coord]
      field_simp
      unfold jac
      linear_combination -ecc x * sin_sq_add_cos_sq F
    · refine (((hasDerivAt_cos F).const_mul (-K x)).div hd hn).congr_deriv ?_
      simp [coord]
      field_simp
      unfold jac
      ring
  unfold avg
  simp_rw [coord_length hx]
  have hi := (hc.div (hj.pow 3) (fun F => pow_ne_zero _ (jac_pos hx F).ne') |>.mul hj)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun F _ => hp F)
    (hi.intervalIntegrable _ _)]
  simp [P, jac]

end SpatialKAM.RPS.Mixed
