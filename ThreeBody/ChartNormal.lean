module

public import ThreeBody.ChartDerivative
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! TB-68 / R16c §4, R16d §5. A single analytic normal truncation on an
ambient chart, with a tail estimate only where the larger disk fits. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart

open Metric PlanetaryBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Scalar differentiation in the last variable preserves joint analyticity.
Each step evaluates the joint derivative on the fixed vector `(0, 1)`. -/
private theorem analytic_scalar_deriv {F : E × ℂ → ℂ} {p : E × ℂ}
    (h : AnalyticAt ℂ F p) (n : ℕ) :
    AnalyticAt ℂ (fun q : E × ℂ => iteratedDeriv n (fun t => F (q.1, t)) q.2) p := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    let ev := ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))
    refine ((ev.analyticAt _).comp ih.fderiv).congr ?_
    filter_upwards [ih.eventually_analyticAt] with q hq
    rw [iteratedDeriv_succ]
    have line := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ line rfl).deriv.symm

/-- Only the germ of `f` at the retracted point is needed for each coefficient. -/
theorem analytic_normal_coeff {P : E → E} {f : E → ℂ} {y : E}
    (hp : AnalyticAt ℂ P y) (hf : AnalyticAt ℂ f (P y)) (n : ℕ) :
    AnalyticAt ℂ (fun x => coeff (fun t : ℂ => f (P x + t • (x - P x))) n) y := by
  have hx := (ContinuousLinearMap.fst ℂ E ℂ).analyticAt (y, 0)
  have ht := (ContinuousLinearMap.snd ℂ E ℂ).analyticAt (y, 0)
  have hp' := hp.comp hx
  have joint : AnalyticAt ℂ
      (fun q : E × ℂ => f (P q.1 + q.2 • (q.1 - P q.1))) (y, 0) :=
    hf.comp_of_eq (hp'.fun_add (ht.fun_smul (hx.fun_sub hp'))) (by simp)
  unfold coeff
  exact analyticAt_const.fun_smul (analytic_scalar_deriv joint n).curry_left

private theorem line_mem {v a : E} {r R : ℝ} (room : r * ‖v‖ ≤ R)
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) r) : a + t • v ∈ closedBall a R := by
  have h : ‖t‖ ≤ r := by simpa [mem_closedBall_iff_norm] using ht
  simpa [mem_closedBall_iff_norm, norm_smul] using
    (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans room

/-- Truncate at order `J` on the normal line based at `P y`. Radius `ρ`
controls growth on all of `S`; radius two gives accuracy at the required
points, without requiring `f` to be analytic throughout `S`. -/
theorem two_radius_line {S : Set E} {P : E → E} {f : E → ℂ} {D R M ρ : ℝ}
    (hp : AnalyticOnNhd ℂ P S) (disp : ∀ y ∈ S, ‖y - P y‖ ≤ D)
    (hf : ∀ y ∈ S, AnalyticOnNhd ℂ f (closedBall (P y) R))
    (bound : ∀ y ∈ S, ∀ u ∈ closedBall (P y) R, ‖f u‖ ≤ M)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (room : ρ * D ≤ R) (hm : 0 ≤ M) (hr : 0 < R)
    (J : ℕ) :
    ∃ U : E → ℂ, AnalyticOnNhd ℂ U S ∧
      (∀ y ∈ S, ‖U y‖ ≤ J * (M / ρ^J)) ∧
      ∀ y ∈ S, DiffContOnCl ℂ (fun t : ℂ => f (P y + t • (y-P y))) (ball 0 2) →
        (∀ t ∈ sphere (0:ℂ) 2, ‖f (P y + t • (y-P y))‖ ≤ M) →
        ‖U y - f y‖ ≤ 2*M / 2^J := by
  let A := fun (n : ℕ) (y : E) => coeff (fun t : ℂ => f (P y + t • (y - P y))) n
  refine ⟨fun y => ∑ n ∈ Finset.range J, A n y, ?_, ?_, ?_⟩
  · apply Finset.analyticOnNhd_fun_sum
    intro n _ y hy
    exact analytic_normal_coeff (hp y hy) (hf y hy _ (mem_closedBall_self hr.le)) n
  · intro y hy
    have small := (mul_le_mul_of_nonneg_left (disp y hy) hρ.le).trans room
    exact chart_bound hρ hρ' hm (line_hol (hf y hy) small)
      (fun _ ht => bound y hy _ (line_mem small (sphere_subset_closedBall ht))) J
  · intro y _ hol bd
    simpa [A] using normal_tail hol bd J

theorem two_radius {S : Set E} {P : E → E} {f : E → ℂ} {D R M ρ : ℝ}
    (hp : AnalyticOnNhd ℂ P S) (disp : ∀ y ∈ S, ‖y - P y‖ ≤ D)
    (hf : ∀ y ∈ S, AnalyticOnNhd ℂ f (closedBall (P y) R))
    (bound : ∀ y ∈ S, ∀ u ∈ closedBall (P y) R, ‖f u‖ ≤ M)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (room : ρ * D ≤ R) (hm : 0 ≤ M) (hr : 0 < R)
    (J : ℕ) :
    ∃ U : E → ℂ, AnalyticOnNhd ℂ U S ∧
      (∀ y ∈ S, ‖U y‖ ≤ J * (M / ρ^J)) ∧
      ∀ y ∈ S, 2 * ‖y - P y‖ ≤ R → ‖U y - f y‖ ≤ 2*M / 2^J := by
  obtain ⟨U,h,b,t⟩ := two_radius_line hp disp hf bound hρ hρ' room hm hr J
  exact ⟨U,h,b,fun y hy large => t y hy (line_hol (hf y hy) large)
    (fun _ ht => bound y hy _ (line_mem large (sphere_subset_closedBall ht)))⟩

end ThreeBody.Chart
