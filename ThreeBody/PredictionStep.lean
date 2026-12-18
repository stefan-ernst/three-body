module

public import ThreeBody.PredictionMotion
public import ThreeBody.PredictionSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The two realizations of one mathematical signed cell.
The Taylor series is used to construct a proof witness, not as a
subroutine for the binary program. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Chart MvPolynomial Set Metric Filter Topology
open scoped NNReal

def realStep (m : Body → ℚ) (h : ℚ) (x : Z) : Z :=
  fun i => ∑' j, eval x (Cell.poly m h j i)

def complexStep (m : Body → ℚ) (h : ℚ) (x : CZ) : CZ :=
  fun i => ∑' j, eval₂Hom Complex.ofRealHom x (Cell.poly m h j i)

variable {m : Body → ℚ} {h : ℚ} {R : ℝ}

theorem step_real (x : Z) :
    complexStep m h (Chart.embed x) = Chart.embed (realStep m h x) := by
  funext i
  simp only [complexStep,realStep,Chart.embed_apply,Cell.poly_real,Complex.ofReal_tsum]

theorem iterate_real (x : Z) (j : ℕ) :
    (complexStep m h)^[j] (Chart.embed x) = Chart.embed ((realStep m h)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,step_real,Function.iterate_succ_apply']

theorem step_analytic (safe : Cell.Safe m h R) {x : CZ} (small : ‖x‖+1 ≤ R) :
    AnalyticAt ℂ (complexStep m h) x := by
  have hr : 0 ≤ R := zero_le_one.trans safe.1
  apply analyticAt_pi_iff.mpr
  intro i
  apply analytic_series (f := fun j y => eval₂Hom Complex.ofRealHom y (Cell.poly m h j i))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left R)
    (fun _ => by positivity) (fun _ _ _ => Cell.poly_hol _ _)
  intro j y hy
  have bound : ‖y‖ ≤ R := by
    rw [mem_closedBall_iff_norm] at hy
    linarith [norm_le_norm_sub_add y x]
  exact (CellLie.eval_box_hom Complex.ofRealHom (fun b => by simp) safe.1 bound _).trans
    (safe.small.weighted i j)

theorem iterate_analytic (safe : Cell.Safe m h R) {x : CZ} {j : ℕ}
    (bd : ∀ i < j, ‖(complexStep m h)^[i] x‖+1 ≤ R) :
    AnalyticAt ℂ ((complexStep m h)^[j]) x := by
  induction j with
  | zero => exact analyticAt_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact (step_analytic safe (bd j (by omega))).comp (ih fun i hi => bd i (by omega))

theorem cell_exists (safe : Cell.Safe m h R) {x : Z} (small : ‖x‖+1 ≤ R) :
    ∃ y, Cell.Arc m h R x y := by
  have smooth : ContDiff ℝ 1 (vector m h) :=
    smooth_field (fun i => (m i:ℝ)) (h:ℝ)
  obtain ⟨K,lip⟩ := smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x 1)
  let t₀ : Icc (-2:ℝ) 2 := ⟨0,by norm_num,by norm_num⟩
  have pl : IsPicardLindelof (fun _ => vector m h) t₀ x 1 0 (1/4) K := by
    refine ⟨fun _ _ => by simpa using lip,fun _ _ => continuousOn_const,?_,?_⟩
    · intro _ _ y hy
      have near : ‖y-x‖ ≤ 1 := by simpa [mem_closedBall,dist_eq_norm] using hy
      have byR : ‖y‖ ≤ R := by linarith [norm_le_norm_sub_add y x]
      exact (speed safe byR).trans (by norm_num)
    · norm_num [t₀]
  obtain ⟨w,init,dw⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have deriv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt w (vector m h (w s)) s :=
    (dw s ⟨by linarith [hs.1],by linarith [hs.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
  change w 0 = x at init
  have bound := unit_bound safe (w := w) (by rwa [init]) deriv
  exact ⟨w 1,w,init,rfl,fun s hs => ⟨bound s hs,deriv s hs⟩⟩

theorem step_eq (safe : Cell.Safe m h R) {x y : Z}
    (small : ‖x‖ ≤ R) (arc : Cell.Arc m h R x y) : realStep m h x = y := by
  funext i
  let f := fun j => eval x (Cell.poly m h j i)
  have sum : Summable f := by
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).mul_left R).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs]
    exact safe.small.value small i j
  apply tendsto_nhds_unique (sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R
  rw [mul_zero] at tend
  apply squeeze_zero (fun _ => norm_nonneg _) _ tend
  intro j
  simpa only [Function.comp_apply,Real.norm_eq_abs,f,← Cell.coeff_poly,ulp,one_div_pow]
    using (safe.expansion arc).tail i j

theorem step_arc (safe : Cell.Safe m h R) {x : Z} (small : ‖x‖+1 ≤ R) :
    Cell.Arc m h R x (realStep m h x) := by
  obtain ⟨y,arc⟩ := cell_exists safe small
  rwa [step_eq safe (by linarith : ‖x‖ ≤ R) arc]

end ThreeBody.PredictionTarget
