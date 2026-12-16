module

public import ThreeBody.Clock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The Lagrange family as a test of the clock transformation.
Assume the triangle stays equilateral on an interval, not merely at one instant.
Its size may vary. The inverse radius is a shifted oscillator in the new clock. -/
@[expose] public section
noncomputable section
namespace ThreeBody

def Equilateral (r : Sides) : Prop := r.r01 = r.r02 ∧ r.r01 = r.r12
def radius (x : Path 3) (t : ℝ) := separation (x t 0) (x t 1)
def totalMass (m : Body → ℝ) := m 0 + m 1 + m 2
def speedSq (w : Path 3) (t : ℝ) := dot (w t 1 - w t 0) (w t 1 - w t 0)
def product01 (x w : Path 3) (t : ℝ) := radial (x t) (w t) 0 1
def rate (x w : Path 3) (t : ℝ) := product01 x w t / radius x t

-- Squared specific angular momentum of edge 01, not of the whole system.
def arealSq (x w : Path 3) (t : ℝ) :=
  radius x t ^ 2 * speedSq w t - product01 x w t ^ 2

theorem arealSq_cross (x w : Path 3) (t : ℝ) :
    let n := cross (x t 1 - x t 0) (w t 1 - w t 0)
    arealSq x w t = dot n n := by
  simp only [arealSq, radius, ← edge_length, length_sq, gram, speedSq, product01, radial]

variable {m : Body → ℝ} {T : Set ℝ} {x w : Path 3} {t : ℝ}

theorem equilateral_force (m : Body → ℝ) {r : Sides} (he : Equilateral r) :
    force m r = (-(totalMass m) / r.r01^3) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [force, invCube, totalMass, ← he.1, ← he.2] <;> ring

-- Relative acceleration along edge 01 is central whenever the three lengths agree.
theorem equilateral_accel (m : Body → ℝ) (he : Equilateral (lengths x t)) :
    accel m (x t) 1 - accel m (x t) 0 =
      (-totalMass m / radius x t ^ 3) • (x t 1 - x t 0) := by
  obtain ⟨ha, hb⟩ := he
  simp only [lengths] at ha hb
  funext k
  simp [accel, Fin.sum_univ_three, totalMass, radius, ← ha, ← hb,
    separation_symm (x t 1) (x t 0)]
  ring

theorem Solves.radius_deriv (h : Solves m T x w) (ht : t ∈ T) :
    HasDerivAt (radius x) (rate x w t) t := h.distance_deriv ht (by decide : (0 : Body) ≠ 1)

theorem Solves.product_deriv (h : Solves m T x w) (ht : t ∈ T)
    (he : Equilateral (lengths x t)) :
    HasDerivAt (product01 x w) (speedSq w t - totalMass m / radius x t) t := by
  apply (h.radial_deriv ht 0 1).congr_deriv
  unfold bend
  rw [equilateral_accel m he]
  have factor (a : ℝ) (v : V3) : dot v (a • v) = a * dot v v := by
    simp [dot, Fin.sum_univ_three]
    ring
  rw [factor, ← length_sq (x t 1 - x t 0), edge_length]
  have hr : radius x t ≠ 0 := (h.apart t ht 0 1 (by decide)).ne'
  change speedSq w t + _ * radius x t ^ 2 = _
  field_simp
  ring

theorem Solves.areal_deriv (h : Solves m T x w) (ht : t ∈ T)
    (he : Equilateral (lengths x t)) : HasDerivAt (arealSq x w) 0 t := by
  have hr : radius x t ≠ 0 := (h.apart t ht 0 1 (by decide)).ne'
  have dv (k : Fin 3) := (h.gravity t ht 1 k).fun_sub (h.gravity t ht 0 k)
  have ds : HasDerivAt (speedSq w) (-2 * totalMass m * product01 x w t / radius x t ^ 3) t := by
    apply (dot_deriv (p := fun s => w s 1 - w s 0) (q := fun s => w s 1 - w s 0)
      (u := accel m (x t) 1 - accel m (x t) 0) (v := accel m (x t) 1 - accel m (x t) 0)
      dv dv).congr_deriv
    rw [equilateral_accel m he]
    simp [product01, radial, dot, Fin.sum_univ_three]
    ring
  apply ((((h.radius_deriv ht).fun_pow 2).fun_mul ds).fun_sub
    ((h.product_deriv ht he).fun_pow 2)).congr_deriv
  simp [rate]
  field_simp
  ring

def radialAccel (m : Body → ℝ) (x w : Path 3) (t : ℝ) :=
  arealSq x w t / radius x t ^ 3 - totalMass m / radius x t ^ 2

theorem Solves.rate_deriv (h : Solves m T x w) (ht : t ∈ T)
    (he : Equilateral (lengths x t)) :
    HasDerivAt (rate x w) (radialAccel m x w t) t := by
  have hr : radius x t ≠ 0 := (h.apart t ht 0 1 (by decide)).ne'
  apply ((h.product_deriv ht he).fun_div (h.radius_deriv ht) hr).congr_deriv
  unfold radialAccel rate arealSq
  field_simp
  ring

theorem Solves.areal_constant (h : Solves m T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    (he : ∀ s ∈ T, Equilateral (lengths x s)) {s : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    arealSq x w s = arealSq x w t :=
  ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (h.areal_deriv hr (he r hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => (h.areal_deriv hr (he r hr)).deriv) hs ht

theorem Solves.equilateral_scaled (h : Solves m T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    (he : ∀ s ∈ T, Equilateral (lengths x s)) {s : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    scaledForce (force m (lengths x t)) (radius x t) (radialAccel m x w t) =
      (-arealSq x w s) • 1 := by
  have hr : radius x t ≠ 0 := (h.apart t ht 0 1 (by decide)).ne'
  rw [h.areal_constant ho hc he hs ht, scaledForce, equilateral_force _ (he t ht),
      smul_smul, ← add_smul]
  congr 1
  change radius x t ^ 4 * (-totalMass m / radius x t ^ 3) + _ = _
  unfold radialAccel
  field_simp
  ring

-- Propagate one oscillator component without differentiating an inverse clock.
-- Hold the target time fixed and differentiate the right side in the start time.
theorem oscillator {z p τ : ℝ → ℝ} {ω s : ℝ} (hω : ω ≠ 0)
    (ho : IsOpen T) (hc : IsPreconnected T) (hs : s ∈ T) (ht : t ∈ T)
    (dτ : ℝ → ℝ) (hτ : ∀ r ∈ T, HasDerivAt τ (dτ r) r)
    (hz : ∀ r ∈ T, HasDerivAt z (p r * dτ r) r)
    (hp : ∀ r ∈ T, HasDerivAt p (-ω^2 * z r * dτ r) r) :
    z t = z s * Real.cos (ω * (τ t - τ s)) + p s / ω * Real.sin (ω * (τ t - τ s)) := by
  let θ := fun r => ω * (τ t - τ r)
  let f := fun r => z r * Real.cos (θ r) + p r / ω * Real.sin (θ r)
  have df (r : ℝ) (hr : r ∈ T) : HasDerivAt f 0 r := by
    have dθ := ((hτ r hr).const_sub (τ t)).const_mul ω
    apply (((hz r hr).fun_mul dθ.cos).fun_add
      (((hp r hr).div_const ω).fun_mul dθ.sin)).congr_deriv
    field_simp
    ring
  have eq : f t = f s := ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (df r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (df r hr).deriv) ht hs
  simpa [f, θ] using eq

-- Binet's formula for an equilateral solution of arbitrary positive masses.
-- The clock is an input: a formula in τ is not an explicit inversion of t(τ).
theorem Solves.inverse_radius (h : Solves m T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    (he : ∀ r ∈ T, Equilateral (lengths x r)) {s ω : ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (hne : ω ≠ 0) (hω : ω^2 = arealSq x w s)
    {τ : ℝ → ℝ} (hτ : ∀ r ∈ T, HasDerivAt τ ((radius x r ^ 2)⁻¹) r) :
    (radius x t)⁻¹ = totalMass m / ω^2 +
      ((radius x s)⁻¹ - totalMass m / ω^2) * Real.cos (ω * (τ t - τ s)) -
      rate x w s / ω * Real.sin (ω * (τ t - τ s)) := by
  let z := fun r => (radius x r)⁻¹ - totalMass m / ω^2
  let p := fun r => -rate x w r
  have hz (r : ℝ) (hr : r ∈ T) : HasDerivAt z (p r * (radius x r ^ 2)⁻¹) r := by
    apply (((h.radius_deriv hr).fun_inv (h.apart r hr 0 1 (by decide)).ne').sub_const
      (totalMass m / ω^2)).congr_deriv
    simp only [p, div_eq_mul_inv]
  have hp (r : ℝ) (hr : r ∈ T) : HasDerivAt p (-ω^2 * z r * (radius x r ^ 2)⁻¹) r := by
    have hpos : radius x r ≠ 0 := (h.apart r hr 0 1 (by decide)).ne'
    apply (h.rate_deriv hr (he r hr)).neg.congr_deriv
    rw [radialAccel, ← h.areal_constant ho hc he hs hr, ← hω]
    unfold z
    field_simp
  have eq := oscillator hne ho hc hs ht (fun r => (radius x r ^ 2)⁻¹) hτ hz hp
  unfold z p at eq
  rw [sub_eq_iff_eq_add.mp eq]
  ring

end ThreeBody
