module

public import SpatialKAM.AnalyticTilt
public import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.DiagonalJet.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-73. Unit-axis Poincaré orbits for the trace of the projected
Hessian. The average dipole vanishes for every small eccentricity. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary KAM.Kepler SecularForm Real

def orbit (s t : ℝ) : Fast := (poincare 1 1 (![t,s],![1,0])).1
def ecc (s : ℝ) := √(1 - s^2/4) * s
def spin (s : ℝ) := 1 - s^2/2
def jac (s F : ℝ) := 1 - ecc s * cos F
def anomaly (s t : ℝ) := keplerLong t ![ecc s,0]

theorem circular (t : ℝ) : orbit 0 t = orbitalUnit t := by
  simp [orbit,poincare_circular_fst]

theorem rescale {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    (poincare 1 1 (![t,s],![r,0])).1 = r^2 • orbit (s/√r) t := by
  have hk : poincareK (![t,s],![r,0]) = poincareK (![t,s/√r],![1,0]) := by
    simp [poincareK,poincareGamma,div_pow,sq_sqrt hr.le]; ring
  have hv : poincareV (![t,s],![r,0]) = poincareV (![t,s/√r],![1,0]) := by
    ext i
    fin_cases i <;> simp [poincareV,poincareGamma,div_pow,sq_sqrt hr.le]
    rw [Real.sqrt_div' _ hr.le]
    ring_nf
  simp only [orbit,poincare,poincareF,hk,hv,Matrix.cons_val_zero,one_pow,mul_one,div_one,one_smul]

theorem elements (s t : ℝ) :
    poincareV (![t,s],![1,0]) = ![ecc s,0] ∧ poincareK (![t,s],![1,0]) = spin s := by
  constructor
  · ext i
    fin_cases i <;> simp [poincareV,poincareGamma,ecc]
    left; ring_nf
  · simp [poincareK,poincareGamma,spin]

theorem jac_eq (s : ℝ) : keplerJac ![ecc s,0] = jac s := by
  funext F; simp [keplerJac,planeDot_fin2,orbitalUnit,jac]

variable {s : ℝ} (hs : |s| < 1)
include hs

theorem dom (t : ℝ) : (![t,s],![1,0]) ∈ poincareDom := by
  refine ⟨one_pos,?_⟩
  change (s^2 + (0:ℝ)^2)/2 < 1
  nlinarith [abs_lt.mp hs |>.1,abs_lt.mp hs |>.2]

theorem small_ecc : planeLength ![ecc s,0] < 1 := by
  rw [← (elements s 0).1]
  exact (poincare_facts (dom hs 0)).2.2.2.2.2.1

theorem jac_pos (F : ℝ) : 0 < jac s F := by
  rw [← jac_eq]; exact keplerJac_pos (small_ecc hs) F

theorem radius (t : ℝ) : planeLength (orbit s t) = jac s (anomaly s t) := by
  rw [orbit,planeLength_poincare_fst one_pos one_pos (dom hs t),poincareF,
    (elements s t).1,jac_eq]
  simp [anomaly]

theorem eccentric (t : ℝ) :
    orbit s t = ![cos (anomaly s t) - ecc s, spin s * sin (anomaly s t)] := by
  have hj := (poincare_facts (dom hs t)).2.2.2.2.1
  have hk := (poincare_facts (dom hs t)).2.1
  rw [(elements s t).1,(elements s t).2] at hj
  rw [(elements s t).2] at hk
  simp [planeSq_fin2] at hj
  ext i
  fin_cases i <;> simp [orbit,poincare,poincareF,(elements s t).1,(elements s t).2,
    planeDot_fin2,orbitalUnit,anomaly]
  field_simp
  linear_combination cos (keplerLong t ![ecc s,0]) * hj

theorem smooth {t : ℝ} : ContDiffAt ℝ 2 (Function.uncurry orbit) (s,t) := by
  let g := fun x : ℝ × ℝ => (![x.2,x.1],![(1:ℝ),0])
  have hg : ContDiff ℝ 2 g := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun j => ?_) contDiff_const
    fin_cases j <;> simp <;> fun_prop
  exact (((analyticOnNhd_poincare (m := 1) (κ := 1) _ (dom hs t)).contDiffAt).comp
    (f := g) (s,t) hg.contDiffAt).fst

theorem continuous_orbit : Continuous (orbit s) :=
  continuous_iff_continuousAt.mpr fun t => (smooth hs (t := t)).continuousAt.comp
    (f := fun t => (s,t)) (continuousAt_const.prodMk continuousAt_id)

theorem dipole (x : Fast) :
    ∫ t in (0:ℝ)..2*π, planeDot x (orbit s t) / planeLength (orbit s t)^3 = 0 := by
  let G := fun F => (x 0 * (cos F - ecc s) + x 1 * (spin s * sin F)) / jac s F ^ 3
  have hj : Continuous (jac s) := by unfold jac; fun_prop
  have hg : Continuous G := Continuous.div (by fun_prop) (hj.pow 3)
    fun F => pow_ne_zero _ (jac_pos hs F).ne'
  have hp : Function.Periodic G (2*π) := fun F => by simp [G,jac]
  have he (t) : planeDot x (orbit s t) / planeLength (orbit s t)^3 = G (anomaly s t) := by
    rw [radius hs,eccentric hs,planeDot_fin2]; rfl
  let P := fun F => (x 0 * sin F - x 1 * spin s * cos F) / jac s F
  have hd (F) : HasDerivAt P (G F * jac s F) F := by
    have h := (((hasDerivAt_sin F).const_mul (x 0)).sub
      ((hasDerivAt_cos F).const_mul (x 1 * spin s))).div
        (((hasDerivAt_cos F).const_mul (ecc s)).const_sub 1) (jac_pos hs F).ne'
    refine h.congr_deriv ?_
    have hJ := jac_pos hs F
    unfold G
    unfold jac at hJ ⊢
    simp only [Pi.sub_apply]
    rw [div_mul_eq_mul_div,pow_succ _ 2,mul_div_mul_right _ _ hJ.ne']
    congr 1
    linear_combination -x 0 * ecc s * (cos_sq_add_sin_sq F)
  simp_rw [he]
  unfold anomaly
  rw [integral_keplerLong_comp (small_ecc hs) hg hp,jac_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hg.mul hj).intervalIntegrable _ _)]
  simp [P,jac]

end SpatialKAM.RPS.Hierarchy
