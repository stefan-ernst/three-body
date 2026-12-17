module
public import ThreeBody.FlybyFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape Escape.Coupling Escape.Power Set

def track (a : Input) (u : Curve) : Path 3 := fun t i k =>
  a.p i k + a.v i k*t + part (integral u t) i k

def velocity (a : Input) : Path 3 := fun t =>
  a.v + part (integral (pull a (correction a)) t)

@[simp] theorem track_zero (a : Input) (u : Curve) : track a u 0 = a.p := by
  funext i k
  simp [track,part,integral,prim]

@[simp] theorem velocity_zero (a : Input) : velocity a 0 = a.v := by
  funext i k
  simp [velocity,part,integral,prim]

variable {a : Input} {R B t : ℝ}

theorem scale (a : Input) (u : Curve) (ht : 0 ≤ t) :
    (U t)⁻¹ • track a u t = point a u t := by
  funext i k
  simp only [Pi.smul_apply,smul_eq_mul,track,integral_eq _ ht,point,line,div_eq_inv_mul]
  ring

namespace Corridor
variable (h : Corridor a R B)
include h

theorem clearance (ht : 0 ≤ t) (i j : Body) (ij : i ≠ j) :
    R/2*U t ≤ separation (track a (correction a) t i) (track a (correction a) t j) := by
  have l := (h.lengths ht (near a h.valid ht) i j ij).1
  rw [← scale a _ ht,scaled _ (Power.up ht)] at l
  exact (le_div_iff₀ (Power.up ht)).mp l

theorem solves : Solves a.m ray (track a (correction a)) (velocity a) where
  positive := h.positive
  apart t ht i j ij := lt_of_lt_of_le (mul_pos (half_pos h.radius) (Power.up ht))
    (h.clearance ht i j ij)
  velocity t ht i k := by
    apply ((line_deriv _ _ t).fun_add (integral_deriv h.valid.cont ht i k)).congr_deriv
    rw [h.fixed ht,velocity,integral_eq _ ht]
    rfl
  gravity t ht i k := by
    apply ((integral_deriv (h.regular h.valid) ht i k).const_add (a.v i k)).congr_deriv
    rw [pull,← scale a _ ht]
    simp only [part,Pi.smul_apply,lift,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re]
    simp only [accel,scaled _ (Power.up ht),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · simp
    · have := Power.up ht
      simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv,mul_pow]
      field_simp

theorem distance {x v : Path 3} (ht : 0 ≤ t) (s : Solves a.m (Icc 0 t) x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) (i j : Body)
    {u : Curve} (hu : ContinuousOn u ray) {b : ℝ} (hb : 0 ≤ b)
    (d : ∀ r ≥ 0, ‖correction a r-u r‖ ≤ b) :
    |separation (x t i) (x t j)-separation (track a u t i) (track a u t j)| ≤ 4*(b*t) := by
  rw [pair_unique s h.solves ht (by simpa) (by simpa) i j]
  apply change_bound _ _ _ _ (by positivity)
  intro l k
  simp only [track,integral_eq _ ht,add_sub_add_left_eq_sub,part]
  have e := primitive_bound (u:=fun r => correction a r-u r) d ht
  rw [← prim_diff h.valid.cont hu ht] at e
  exact (Complex.abs_re_le_norm _).trans ((entry _ l k).trans e)

end Corridor
end ThreeBody.Spatial.Flyby
