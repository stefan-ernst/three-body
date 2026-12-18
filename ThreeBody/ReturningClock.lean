module

public import ThreeBody.PowerStability
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-129. Removing bounded oscillations in the actual phases,
without shadowing unperturbed angles or cutting at each return. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturningClock
open Set Escape.Power Complex

/-- The coefficients include the nominal frequency divisors.
Only the weighted mismatch of actual and nominal rates is charged. -/
theorem modes {n : ℕ} {T K M b : ℝ} {f v : ℝ → ℂ} {z : Fin n → ℝ → ℂ}
    {a : Fin n → ℂ} {w q : Fin n → ℝ → ℝ}
    (time : 0 ≤ T) (initial : f 0 = 0) (rate : 0 ≤ K)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t)
    (dz : ∀ i t, t ∈ Icc 0 T → HasDerivAt (z i) (I * w i t * z i t) t)
    (unit : ∀ i t, t ∈ Icc 0 T → ‖z i t‖ = 1)
    (size : ∑ i, ‖a i‖ ≤ M)
    (res : ∀ t ∈ Icc 0 T, ‖v t - ∑ i, a i * q i t * z i t‖ +
      ∑ i, ‖a i‖ * |q i t - w i t| ≤ K * ‖f t‖ + b) :
    ‖f T‖ ≤ M + gronwallBound M K (K*M+b) T := by
  let P := fun t => ∑ i, (-I*a i)*z i t
  let D := fun t => ∑ i, a i * w i t * z i t
  have small (t) (ht : t ∈ Icc 0 T) : ‖P t‖ ≤ M := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) size)
    simp [unit i t ht]
  have dp (t) (ht : t ∈ Icc 0 T) : HasDerivAt P (D t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply ((dz i t ht).const_mul (-I*a i)).congr_deriv
    linear_combination -a i * (w i t : ℂ) * z i t * Complex.I_sq
  have split (t) (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ M + ‖f t - P t‖ := by
    simpa using (norm_add_le (P t) (f t - P t)).trans (add_le_add_left (small t ht) _)
  have dg (t) (ht : t ∈ Icc 0 T) := (df t ht).fun_sub (dp t ht)
  apply (split T ⟨time,le_rfl⟩).trans
  apply add_le_add_right
  suffices ‖f T - P T‖ ≤ gronwallBound M K (K*M+b) (T-0) by simpa using this
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => f t - P t) (f' := fun t => v t - D t)
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ ?_ T (right_mem_Icc.mpr time)
  · simpa [initial] using small 0 ⟨le_rfl,time⟩
  intro t ht
  have h := Ico_subset_Icc_self ht
  let F := ∑ i, a i * q i t * z i t
  have err : ‖F - D t‖ ≤ ∑ i, ‖a i‖ * |q i t - w i t| := by
    unfold F D
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, unit i t h]
    rw [Complex.norm_real, Real.norm_eq_abs, mul_one]
  calc
    ‖v t - D t‖ ≤ ‖v t - F‖ + ‖F - D t‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ K * ‖f t‖ + b := (add_le_add le_rfl err).trans (res t h)
    _ ≤ K * ‖f t - P t‖ + (K*M+b) := by
      linarith [mul_le_mul_of_nonneg_left (split t h) rate]

private theorem quadratic {h : ℝ} (hh : 9/10 ≤ h) (l : ℝ) :
    |(l^2-1)/(2*h^2) + 1/2 - (h-1)| ≤ l^2 + 2*(h-1)^2 := by
  have hp : 0 < h := by linarith
  have pos : 0 < 2*h^2 := by positivity
  have eq : (l^2-1)/(2*h^2) + 1/2 - (h-1) =
      (l^2-(2*h+1)*(h-1)^2)/(2*h^2) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  have a := mul_le_mul_of_nonneg_right (show 1 ≤ 2*h^2 by nlinarith) (sq_nonneg l)
  have b := mul_le_mul_of_nonneg_right (show 2*h+1 ≤ 4*h^2 by nlinarith) (sq_nonneg (h-1))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity : 0 ≤ (2*h+1)*(h-1)^2)]
  linarith

/-- Eliminate both linear energy changes with the conservation laws.
This bound never differentiates either momentum. -/
theorem spin {h H l L ε ν U U₀ C C₀ B : ℝ}
    (inner : 9/10 ≤ h) (outer : 9/10 ≤ H) (pos : 0 ≤ ε)
    (momentum : 4*ε*(H-1) = -ν*(h-1))
    (energy : (l^2-1)/(2*h^2) + 4*ε*((L^2-1)/(2*H^2)) + U = -1/2 - 2*ε + U₀)
    (potential : |U - U₀ + 3/4*ε^3*(C-C₀)| ≤ B) :
    |(1-ν)*(h-1) - 3/4*ε^3*(C-C₀)| ≤
      l^2 + 2*(h-1)^2 + 4*ε*(L^2 + 2*(H-1)^2) + B := by
  have out := mul_le_mul_of_nonneg_left (quadratic outer L) (show 0 ≤ 4*ε by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 4*ε by positivity), ← abs_mul] at out
  rw [abs_of_nonneg (show 0 ≤ 4*ε by positivity)] at out
  apply abs_le.mpr
  constructor <;> linarith only [energy, momentum, abs_le.mp potential,
    abs_le.mp (quadratic inner l), abs_le.mp out]

/-- A local identity shared by both planar clocks. `d` is the radial
moment, `F` the work of the perturbing acceleration against position. -/
theorem radial {r h d F ω v : ℝ} (spin : r^2*ω = h)
    (moment : r^2*v = h^2+d^2-r+r^2*F) :
    r^2*(ω-1+3*(h-1)-2*v+2*F) =
      -(r-1)^2+3*(h-1)*(r^2-1)-2*(h-1)^2-2*d^2 := by
  linear_combination spin - 2*moment

theorem phase {θ d h C S : ℝ → ℝ} {a β γ T U V W : ℝ}
    (time : 0 ≤ T) (origin : d 0 = 0)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ d t ∧
      DifferentiableAt ℝ S t)
    (energy : ∀ t ∈ Icc 0 T, |h t - 1 - a*(C t - C 0)| ≤ U)
    (radial : ∀ t ∈ Icc 0 T,
      |deriv θ t - 1 + 3*(h t - 1) - 2*deriv d t + β + γ*C t| ≤ V)
    (beat : ∀ t ∈ Icc 0 T, |deriv S t - C t| ≤ W) :
    |θ T - θ 0 - (1 - β + 3*a*C 0)*T| ≤ 2*|d T| +
      |3*a+γ| * |S T - S 0| + (3*U + V + |3*a+γ| * W)*T := by
  let Ω := 1 - β + 3*a*C 0
  let k := 3*a+γ
  let L := 3*U + V + |k| * W
  have bound : |θ T - θ 0 - Ω*T - 2*d T + k*(S T - S 0)| ≤ L*T := by
    refine growOn (f := fun t => θ t - θ 0 - Ω*t - 2*d t + k*(S t - S 0))
      (u := fun t => deriv θ t - Ω - 2*deriv d t + k*deriv S t)
      (g := fun t => L*t) (v := fun _ => L) time ?_ ?_ (by simp [origin]) (by simp) ?_
    · intro t ht
      obtain ⟨y,r,s⟩ := smooth t ht
      simpa using ((((y.hasDerivAt.sub_const (θ 0)).fun_sub
        ((hasDerivAt_id' t).const_mul Ω)).fun_sub (r.hasDerivAt.const_mul 2)).fun_add
        ((s.hasDerivAt.sub_const (S 0)).const_mul k))
    · exact fun t _ => by simpa using (hasDerivAt_id' t).const_mul L
    · intro t ht
      have m := mul_le_mul_of_nonneg_left (beat t ht) (abs_nonneg k)
      rw [← abs_mul] at m
      unfold L Ω k at *
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp m, abs_le.mp (energy t ht), abs_le.mp (radial t ht)]
  change |θ T - θ 0 - Ω*T| ≤ 2*|d T| + |k| * |S T - S 0| + L*T
  rw [← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp bound, le_abs_self (d T), neg_le_abs (d T),
    le_abs_self (k*(S T - S 0)), neg_le_abs (k*(S T - S 0))]

end ThreeBody.ReturningClock
