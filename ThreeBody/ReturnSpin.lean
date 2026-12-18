module

public import ThreeBody.VirialClock
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-98. Changes in axial angle at fixed energy. Each cut can
use its own local section. Only the two endpoint terms survive. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnSpin
open LaunchVariation VirialClock Set

def turn (e : V3) (x : Triple) : Triple := fun i => cross e (x i)

theorem split (m : Body → ℝ) (x v u w : Triple) (e : V3) (a : ℝ) :
    beta m x v (u + a • turn e x) (w + a • turn e v) =
      beta m x v u w + a * dot e (angular m x v) := by
  have h (i : Body) :
      dot (v i) (u i + a • cross e (x i)) + 2*dot (x i) (w i + a • cross e (v i)) =
        dot (v i) (u i) + 2*dot (x i) (w i) - a * dot e (cross (x i) (v i)) := by
    simp [dot, cross, Fin.sum_univ_three]
    ring
  have d : dot e (angular m x v) = ∑ i, m i * dot e (cross (x i) (v i)) := by
    simp [dot, angular, weighted, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [d]
  unfold beta deltaD pair
  simp only [Pi.add_apply, Pi.smul_apply, turn, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by linear_combination -m i * h i

/-- The inputs `u₀,w₀` and `u₁,w₁` are endpoint variations in
the chosen sections, rotated to the actual endpoint frames. -/
theorem endpoint {m : Body → ℝ} {I : Set ℝ} {x v u w : Path 3} {s t : ℝ}
    (a : Solves m I x v) (b : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (fixed : deltaE m (x s) (v s) (u s) (w s) = 0)
    (e : V3) {J : ℝ} (ne : J ≠ 0)
    (js : dot e (angular m (x s) (v s)) = J) (jt : dot e (angular m (x t) (v t)) = J)
    {u₀ w₀ u₁ w₁ : Triple} {p q : ℝ}
    (us : u s = u₀ + p • turn e (x s)) (ws : w s = w₀ + p • turn e (v s))
    (ut : u t = u₁ + q • turn e (x t)) (wt : w t = w₁ + q • turn e (v t)) :
    q - p = (beta m (x s) (v s) u₀ w₀ - beta m (x t) (v t) u₁ w₁) / J := by
  have eq := VirialClock.invariant a b ho hc hs ht fixed
  rw [us,ws,ut,wt,split,split,js,jt] at eq
  apply (eq_div_iff ne).mpr
  linarith

/-- Apply the analytic one-step identity along a radial segment of
a complex source chart. `c` includes division by the axial momentum. -/
theorem change (N : ℕ) (φ c : ℕ → ℝ → ℂ) {B : ℝ}
    (step : ∀ i < N, ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (φ i) (c i s - c (i+1) s) s)
    (first : ∀ s ∈ Ico (0:ℝ) 1, ‖c 0 s‖ ≤ B)
    (last : ∀ s ∈ Ico (0:ℝ) 1, ‖c N s‖ ≤ B) :
    ‖(∑ i ∈ Finset.range N, φ i 1) - ∑ i ∈ Finset.range N, φ i 0‖ ≤ 2*B := by
  apply norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => ∑ i ∈ Finset.range N, φ i s) (f' := fun s => c 0 s - c N s)
  · intro s hs
    have d := HasDerivAt.fun_sum (u := Finset.range N) (A := φ)
      (A' := fun i => c i s - c (i+1) s)
      (fun i hi => step i (Finset.mem_range.mp hi) s hs)
    rw [Finset.sum_range_sub'] at d
    exact d.hasDerivWithinAt
  · intro s hs
    exact (norm_sub_le _ _).trans ((add_le_add (first s hs) (last s hs)).trans_eq
      (two_mul B).symm)

end ThreeBody.ReturnSpin
