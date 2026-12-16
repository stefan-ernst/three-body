module

public import ThreeBody.Circular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The parabolic member of the Lagrange family with unit closest side length.
Barker's equation s + s³/3 = κt supplies a global clock. All three mutual
distances are 1 + s², even for three unequal masses. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Parabolic
open Circular Filter Topology

def cubic (s : ℝ) := s + s^3 / 3

theorem cubic_deriv (s : ℝ) : HasDerivAt cubic (1 + s^2) s := by
  apply ((hasDerivAt_id' s).fun_add (((hasDerivAt_id' s).fun_pow 3).div_const 3)).congr_deriv
  ring

theorem cubic_mono : StrictMono cubic :=
  strictMono_of_deriv_pos fun s => by
    rw [(cubic_deriv s).deriv]
    positivity

/-- Explicit inversion of Barker's equation, with a positive real cube root. -/
def radical (x : ℝ) :=
  let y := 3 * x / 2
  let u := (Real.sqrt (1 + y^2) + y) ^ (3 : ℝ)⁻¹
  u - u⁻¹

theorem cubic_radical (x : ℝ) : cubic (radical x) = x := by
  let y := 3 * x / 2
  let d := Real.sqrt (1 + y^2)
  let u := (d + y) ^ (3 : ℝ)⁻¹
  have hd : -y < d := Real.lt_sqrt_of_sq_lt (by ring_nf; linarith)
  have hp : 0 < d + y := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hp _
  have hc : u^3 = d + y := by
    simpa [u] using Real.rpow_inv_natCast_pow hp.le (by decide : 3 ≠ 0)
  have hi : (d + y)⁻¹ = d - y := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [show d^2 = 1 + y^2 from Real.sq_sqrt (by positivity)]
  calc
    cubic (u - u⁻¹) = (u^3 - (u⁻¹)^3) / 3 := by
      unfold cubic
      field_simp
      ring
    _ = x := by rw [inv_pow, hc, hi]; unfold y; ring

theorem cubic_onto : Function.Surjective cubic := fun x => ⟨radical x, cubic_radical x⟩

def clock : ℝ ≃o ℝ := cubic_mono.orderIsoOfSurjective cubic cubic_onto

def scale (m : Body → ℝ) := Real.sqrt (totalMass m / 2)
def anomaly (m : Body → ℝ) (t : ℝ) := clock.symm (scale m * t)
def side (m : Body → ℝ) (t : ℝ) := 1 + anomaly m t ^ 2

variable {m : Body → ℝ}

theorem scale_pos (hm : ∀ i, 0 < m i) : 0 < scale m :=
  Real.sqrt_pos.mpr (half_pos (mass_pos hm))

theorem mass_eq (hm : ∀ i, 0 < m i) : totalMass m = 2 * scale m ^ 2 := by
  rw [scale, Real.sq_sqrt (half_pos (mass_pos hm)).le]
  ring

theorem barker (m : Body → ℝ) (t : ℝ) : cubic (anomaly m t) = scale m * t :=
  clock.apply_symm_apply _

theorem anomaly_formula (m : Body → ℝ) (t : ℝ) :
    anomaly m t = radical (scale m * t) :=
  cubic_mono.injective ((barker m t).trans (cubic_radical _).symm)

theorem side_pos (m : Body → ℝ) (t : ℝ) : 0 < side m t := by unfold side; positivity

theorem anomaly_deriv (m : Body → ℝ) (t : ℝ) :
    HasDerivAt (anomaly m) (scale m / side m t) t := by
  have h : HasDerivAt clock.symm (side m t)⁻¹ (scale m * t) :=
    HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt
      (f := cubic) (cubic_deriv _) (side_pos m t).ne'
      (Eventually.of_forall fun y => clock.apply_symm_apply y)
  apply (h.comp t ((hasDerivAt_id' t).const_mul (scale m))).congr_deriv
  ring

theorem side_deriv (m : Body → ℝ) (t : ℝ) :
    HasDerivAt (side m) (2 * scale m * anomaly m t / side m t) t := by
  apply (((anomaly_deriv m t).fun_pow 2).const_add 1).congr_deriv
  ring

theorem square_deriv (m : Body → ℝ) (t : ℝ) :
    HasDerivAt (fun u => side m u ^ 2) (4 * scale m * anomaly m t) t := by
  apply ((side_deriv m t).fun_pow 2).congr_deriv
  have hp := side_pos m t
  norm_num
  field_simp
  ring

-- Multiply each centered vertex by (1-s²) + 2s i in its orbital plane.
def position (m : Body → ℝ) : Path 3 := fun t i k =>
  a m i k * (1 - anomaly m t ^ 2) + b m i k * (2 * anomaly m t)

def velocity (m : Body → ℝ) : Path 3 := fun t i k =>
  2 * scale m * (b m i k - a m i k * anomaly m t) / side m t

theorem edge (m : Body → ℝ) (t : ℝ) {i j : Body} (hij : i ≠ j) :
    separation (position m t i) (position m t j) = side m t := by
  apply (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (side_pos m t).le).2
  calc
    _ = ((X j - X i)^2 + (Y j - Y i)^2) * side m t ^ 2 := by
      simp [position, side, a, b, center, Fin.sum_univ_three]
      ring
    _ = _ := by rw [unit_edges hij, one_mul]

theorem distance_formula (m : Body → ℝ) (t : ℝ) {i j : Body} (hij : i ≠ j) :
    separation (position m t i) (position m t j) = 1 + radical (scale m * t) ^ 2 := by
  rw [edge m t hij, side, anomaly_formula]

theorem solves (hm : ∀ i, 0 < m i) : Solves m Set.univ (position m) (velocity m) where
  positive := hm
  apart t _ i j hij := by rw [edge m t hij]; exact side_pos m t
  velocity t _ i k := by
    have d := anomaly_deriv m t
    apply ((((d.fun_pow 2).const_sub 1).const_mul (a m i k)).fun_add
      ((d.const_mul 2).const_mul (b m i k))).congr_deriv
    unfold velocity
    ring
  gravity t _ i k := by
    have hc (l : Fin 3) : ∑ j, m j * position m t j l = 0 := centered_pair hm l _ _
    rw [gravity_of_edges hc (fun _ _ h => edge m t h), mass_eq hm]
    have h := side_pos m t
    have d := ((anomaly_deriv m t).const_mul (a m i k)).const_sub (b m i k)
    apply ((d.const_mul (2 * scale m)).fun_div (side_deriv m t) h.ne').congr_deriv
    unfold position
    field_simp
    unfold side
    ring

end ThreeBody.Parabolic
