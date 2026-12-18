module

public import SpatialKAM.MixedKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact diagonal jets at the regularized endpoint. One circular
partner reduces each entry to a one-dimensional radial mean. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary KAM.Kepler Real Filter
open scoped Topology

private theorem angular {i j : Fin 2} (hij : i ≠ j) {X : ℝ → Fast} {f : ℝ → ℝ}
    (hx : Continuous X) (hf : Continuous f) :
    SecularForm.avg (fun φ : Fast =>
      f (φ i) * planeDot (X (φ i)) (SecularForm.cvec (φ j)) ^ 2) =
      avg (fun u => f u * planeSq (X u)) / 2 := by
  let a := fun u => f u * (X u 0)^2
  let b := fun u => f u * (X u 1)^2
  let c := fun u => 2 * f u * X u 0 * X u 1
  have h0 := continuous_pi_iff.mp hx 0
  have h1 := continuous_pi_iff.mp hx 1
  have ha : Continuous a := hf.mul (h0.pow 2)
  have hb : Continuous b := hf.mul (h1.pow 2)
  have hc : Continuous c := ((continuous_const.mul hf).mul h0).mul h1
  let P := fun φ : Fast => a (φ i) * cos (φ j)^2
  let Q := fun φ : Fast => b (φ i) * sin (φ j)^2
  let R := fun φ : Fast => c (φ i) * (sin (φ j) * cos (φ j))
  have hp : Continuous P := (ha.comp (continuous_apply i)).mul (by fun_prop)
  have hq : Continuous Q := (hb.comp (continuous_apply i)).mul (by fun_prop)
  have hr : Continuous R := (hc.comp (continuous_apply i)).mul (by fun_prop)
  have he (φ : Fast) : f (φ i) * planeDot (X (φ i)) (SecularForm.cvec (φ j)) ^ 2 =
      P φ + Q φ + R φ := by
    simp [P, Q, R, a, b, c, planeDot_fin2, SecularForm.cvec]; ring
  have hsum (u : ℝ) : f u * planeSq (X u) = a u + b u := by
    rw [planeSq_fin2, mul_add]
  have hs : avg (fun u => sin u ^ 2) = 1/2 := by simp [avg]; field_simp
  have ht : avg (fun u => sin u * cos u) = 0 := by
    unfold avg
    rw [integral_sin_mul_cos₁]
    simp
  rw [funext he, add (f := fun φ => P φ + Q φ) (hp.add hq) hr, add hp hq, funext hsum,
    avg_add ha hb]
  unfold P Q R
  rw [SecularForm.avg_two hij a (fun u => cos u^2), SecularForm.avg_two hij b (fun u => sin u^2),
    SecularForm.avg_two hij c (fun u => sin u * cos u)]
  change avg a * avg (fun u => cos u^2) + avg b * avg (fun u => sin u^2) +
    avg c * avg (fun u => sin u * cos u) = _
  rw [avg_sq, hs, ht]; ring

private theorem at_inner {x : ℝ} (hx : |x| < 1) :
    B (0, ![x,0]) = 1 / K x * (3 * avg (fun u => planeSq (point x u)) / 2) := by
  have he (φ : Fast) : kernel (0, ![x,0]) φ =
      3 * planeDot (point x (φ 0)) (SecularForm.cvec (φ 1)) ^ 2 := by
    have hd (u : ℝ) : planeLength (point 0 u) = 1 := by
      rw [position (by norm_num), coord_length (by norm_num)]
      simp [jac, ecc]
    simp only [kernel, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [regular_zero _ _ (point_pos (by norm_num : |(0 : ℝ)| < 1) _), hd, one_pow,
      div_one, circular]
  have ha := angular (by decide : (0 : Fin 2) ≠ 1) (continuous_point hx)
    (continuous_const (y := (3 : ℝ)))
  rw [avg_mul] at ha
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, add_zero, funext he, ha]

private theorem at_outer {x : ℝ} (hx : |x| < 1) :
    B (0, ![0,x]) = 3 * avg (fun u => 1 / planeLength (point x u)^3) / 2 := by
  let f := fun u => 3 / planeLength (point x u)^5
  have hd : Continuous (fun u => planeLength (point x u)) := by
    have hc := continuous_pi_iff.mp (continuous_point hx)
    simp only [planeLength, planeSq_fin2]
    exact ((hc 0 |>.pow 2).add ((hc 1).pow 2)).sqrt
  have hf : Continuous f := continuous_const.div (hd.pow 5)
    fun u => pow_ne_zero _ (point_pos hx u).ne'
  have he (φ : Fast) : kernel (0, ![0,x]) φ =
      f (φ 1) * planeDot (point x (φ 1)) (SecularForm.cvec (φ 0)) ^ 2 := by
    simp only [kernel, Matrix.cons_val_zero, Matrix.cons_val_one, circular,
      regular_zero _ _ (point_pos hx _), f, planeDot_fin2]
    ring
  have hf' (u : ℝ) : f u * planeSq (point x u) = 3 * (1 / planeLength (point x u)^3) := by
    have := point_pos hx u
    rw [← planeLength_sq]
    unfold f
    field_simp
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, add_zero, funext he,
    angular (by decide : (1 : Fin 2) ≠ 0) (continuous_point hx) hf, funext hf', avg_mul]
  norm_num [K]

private theorem extract {f g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (he : f =ᶠ[𝓝 0] fun x => 3/2 + x^2 * g x) :
    iteratedDeriv 2 f 0 / 2 = g 0 := by
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_add (by decide : 0 < 2),
    iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ => x^2) 0) hg.contDiffAt]
  norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.choose]

theorem inner : iteratedDeriv 2 (fun x => B (0, ![x,0])) 0 / 2 = 3 := by
  obtain ⟨g,hg,h₀,he⟩ := inner_radial
  let G := fun x => 3/2 * (g x + 1/2) / K x
  have hG : AnalyticAt ℝ G 0 := by
    unfold G K
    exact (analyticAt_const.mul (hg.add analyticAt_const)).div
      (by fun_prop) (by norm_num)
  have h : (fun x => B (0, ![x,0])) =ᶠ[𝓝 0] fun x => 3/2 + x^2 * G x := by
    filter_upwards [small, he] with x hx h
    rw [at_inner hx, h]
    have := (facts hx).1
    unfold G
    field_simp
    unfold K; ring
  rw [extract hG h]
  norm_num [G,h₀,K]

theorem outer : iteratedDeriv 2 (fun x => B (0, ![0,x])) 0 / 2 = 9/4 := by
  obtain ⟨g,hg,h₀,he⟩ := outer_radial
  have h : (fun x => B (0, ![0,x])) =ᶠ[𝓝 0] fun x => 3/2 + x^2 * (3/2 * g x) := by
    filter_upwards [small, he] with x hx h
    rw [at_outer hx, h]; ring
  rw [extract (analyticAt_const.mul hg) h]
  norm_num [h₀]

end SpatialKAM.RPS.Mixed
