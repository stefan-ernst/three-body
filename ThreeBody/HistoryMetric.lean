module

public import ThreeBody.HistoryBranch
public import ThreeBody.CoOrbital
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Learning a positive form with a free initial value.
The finite estimates apply to a candidate, without its true frame.
The second part tests the metric hypothesis on two rotation laws. -/
@[expose] public section
namespace ThreeBody.HistoryMetric
open Set

/-- A failed search over admissible initial data implies a miss on the
particular hidden history. `R` includes the initial mismatch. -/
theorem freeStart {E F X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (S : Set E) (A : Set X) (R : X → E → F) (fit : X → E)
    (x : X) (u : E) {d K e τ : ℝ}
    (allowed : x ∈ A) (hk : 0 ≤ K)
    (defect : ‖R x u‖ ≤ e)
    (direct : ∀ v ∈ S, ‖R x v - R x u‖ ≤ K * ‖v-u‖)
    (best : ∀ a ∈ A, ∀ v ∈ S, ‖R a (fit a)‖ ≤ ‖R a v‖)
    (miss : ∀ a ∈ A, τ < ‖R a (fit a)‖)
    (margin : K*d + e ≤ τ) : ∀ v ∈ S, d < ‖v-u‖ := by
  intro v hv
  by_contra! near
  have tri := norm_add_le (R x v - R x u) (R x u)
  rw [sub_add_cancel] at tri
  linarith only [tri, best x allowed v hv, miss x allowed, margin, direct v hv,
    defect, mul_le_mul_of_nonneg_left near hk]

/-- The linear equation for the form can be sampled at a proposed
generator. The two generator errors act on opposite slots. -/
theorem changeGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E →L[ℝ] ℝ) (A B : E →L[ℝ] E) (u v : E) :
    |P (B u) v + P u (B v) - (P (A u) v + P u (A v))| ≤
      2 * ‖P‖ * ‖B-A‖ * ‖u‖ * ‖v‖ := by
  have aux (x y : E) : |P x y| ≤ ‖P‖ * ‖x‖ * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (P x |>.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _))
  have h₁ := (aux ((B-A) u) v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((B-A).le_opNorm u) (norm_nonneg P)) (norm_nonneg v))
  have h₂ := (aux u ((B-A) v)).trans
    (mul_le_mul_of_nonneg_left ((B-A).le_opNorm v) (by positivity))
  rw [show P (B u) v + P u (B v) - (P (A u) v + P u (A v)) =
      P ((B-A) u) v + P u ((B-A) v) by simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The test includes the last partial cell ending at a proposed
first exit. No derivative at a repaired join is needed. -/
theorem excludeExit (E : ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) (D lower : ℝ)
    (ord : ∀ i < n, t i ≤ t (i+1))
    (cont : ∀ i < n, ContinuousOn E (Icc (t i) (t (i+1))))
    (rate : ∀ i < n, ∀ x ∈ Ioo (t i) (t (i+1)),
      ∃ d, HasDerivAt E d x ∧ d ≤ D)
    (budget : E (t 0) + D*(t n - t 0) < lower) :
    E (t n) < lower := by
  let f := fun x => E x - D*x
  have step (i : ℕ) (hi : i < n) : f (t (i+1)) ≤ f (t i) := by
    have h (x : ℝ) (hx : x ∈ interior (Icc (t i) (t (i+1)))) :
        ∃ d, HasDerivAt f d x ∧ d ≤ 0 := by
      rw [interior_Icc] at hx
      obtain ⟨d,hd,le⟩ := rate i hi x hx
      exact ⟨_,hd.sub ((hasDerivAt_id' x).const_mul D),by linarith⟩
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc (t i) (t (i+1))) (f := f)
      ((cont i hi).sub (continuousOn_const.mul continuousOn_id))
      (fun x hx => (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => (h x hx).choose_spec.1.deriv.symm ▸ (h x hx).choose_spec.2)
    exact anti (left_mem_Icc.mpr (ord i hi)) (right_mem_Icc.mpr (ord i hi)) (ord i hi)
  have bound (j : ℕ) (hj : j ≤ n) : f (t j) ≤ f (t 0) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (step j hj).trans (ih (by omega))
  have last := bound n le_rfl
  unfold f at last
  linarith

/-- A two-dimensional discounted pullback below the initial form
loses at most the relative determinant loss in each eigenvalue. -/
theorem leak {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ua : a ≤ 1) (ub : b ≤ 1) (prod : 1 - δ ≤ a*b) :
    1 - δ ≤ a ∧ 1 - δ ≤ b :=
  ⟨prod.trans (mul_le_of_le_one_right ha ub), prod.trans (mul_le_of_le_one_left hb ua)⟩

/-- At a common switch, either the original form or its pullback by
diag(2,1/2) has a visible diagonal contrast. -/
theorem contrast (a d : ℝ) :
    (a+d)/2 ≤ |a-d| ∨ (a+d)/2 ≤ |4*a-d/4| := by
  by_contra! h
  have pos := (abs_nonneg _).trans_lt h.1
  linarith only [pos, (abs_lt.mp h.1).1, (abs_lt.mp h.2).2]

/-- The traceless part of a symmetric form rotates through twice
the angle. The input pair is (diagonal difference, twice cross term). -/
theorem doubleAngle (a b d c s : ℝ) :
    let x := a*c^2 - 2*b*c*s + d*s^2
    let y := a*s^2 + 2*b*c*s + d*c^2
    let z := (a-d)*c*s + b*(c^2-s^2)
    x-y = (a-d)*(c^2-s^2) - (2*b)*(2*c*s) ∧
    2*z = (a-d)*(2*c*s) + (2*b)*(c^2-s^2) := by
  dsimp
  constructor <;> ring

end ThreeBody.HistoryMetric
