module

public import ThreeBody.PredictionPhase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. The moving-Sun lift preserves analytic immersion and the
period fibers. Subtract the central body before testing derivative rank. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set

private theorem root_analytic {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ Real.sqrt r := by
  have pos := Real.sqrt_pos.mpr hr
  have sq : AnalyticAt ℝ (fun y : ℝ => y^2) (Real.sqrt r) := by fun_prop
  have der : deriv (fun y : ℝ => y^2) (Real.sqrt r) ≠ 0 := by
    rw [(hasDerivAt_pow 2 _).deriv]
    positivity
  have h : AnalyticAt ℝ (Real.sqrt ∘ fun y : ℝ => y^2) (Real.sqrt r) := by
    apply (analyticAt_id (𝕜 := ℝ)).congr
    filter_upwards [lt_mem_nhds pos] with y hy
    exact (Real.sqrt_sq (le_of_lt hy)).symm
  simpa [Real.sq_sqrt hr.le] using (analyticAt_comp_iff_of_deriv_ne_zero sq der).mp h

def angles (μ : ℚ) (k : ℕ) (K : Five → Relative) (t : Five) :=
  scaled k (reference μ (K t))

private def recover (k : ℕ) : Z →L[ℝ] Relative :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z b i j =>
      let a := if b = 0 then pos z else vel z
      (a i.succ j - a 0 j) * 2^k
    map_add' := by
      intro u v
      funext b i j
      fin_cases b <;> simp [pos,vel] <;> ring
    map_smul' := by
      intro c v
      funext b i j
      fin_cases b <;> simp [pos,vel] <;> ring }

variable {μ : ℚ} {K : Five → Relative}

private theorem recover_angles (μ : ℚ) (k : ℕ) (K : Five → Relative) :
    recover k ∘ angles μ k K = K := by
  funext x b i j
  fin_cases b <;> fin_cases i <;>
    simp [recover,angles,reference,pos,vel,scaled,graph,physical,absolute] <;>
    field_simp <;> ring

theorem reference_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {K : E → Relative} {t : E} (hol : AnalyticAt ℝ K t)
    (apart : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K t 0) i) (absolute μ (K t 0) j)) :
    AnalyticAt ℝ (fun u => scaled k (reference μ (K u))) t := by
  have coord (b i j) : AnalyticAt ℝ (fun u => K u b i j) t :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hol b) i) j
  have raw (b i j) : AnalyticAt ℝ (fun u => absolute μ (K u b) i j) t := by
    have sun : AnalyticAt ℝ (fun u => -(μ:ℝ) * (K u b 0 j + K u b 1 j) / (1+2*μ)) t :=
      (analyticAt_const.mul ((coord b 0 j).add (coord b 1 j))).div_const
    fin_cases i
    · exact sun
    · exact (coord b 0 j).add sun
    · exact (coord b 1 j).add sun
  refine analyticAt_pi_iff.mpr fun i => ?_
  simp only [scaled,reference]
  apply AnalyticAt.div_const
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e)
  · exact raw 0 i j
  · exact raw 1 i j
  have gap := apart (left e) (right e) (by fin_cases e <;> decide)
  have dist : AnalyticAt ℝ (fun u => separation (absolute μ (K u 0) (left e))
      (absolute μ (K u 0) (right e))) t := by
    unfold separation at *
    let s := fun u => ∑ i, (absolute μ (K u 0) (right e) i -
        absolute μ (K u 0) (left e) i)^2
    have sum : AnalyticAt ℝ s t := by
      unfold s
      refine Finset.univ.analyticAt_fun_sum fun i _ => ?_
      exact ((raw 0 (right e) i).sub (raw 0 (left e) i)).pow 2
    exact (root_analytic (Real.sqrt_pos.mp gap)).comp (f := s) sum
  exact dist.inv gap.ne'

theorem angles_analytic (k : ℕ) {t : Five} (hol : AnalyticAt ℝ K t)
    (apart : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K t 0) i) (absolute μ (K t 0) j)) :
    AnalyticAt ℝ (angles μ k K) t :=
  reference_analytic k hol apart

theorem angles_periodic (k : ℕ) (hol : ∀ θ, AnalyticAt ℝ K θ)
    (apart : ∀ θ, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K θ 0) i) (absolute μ (K θ 0) j))
    (rank : ∀ θ, Function.Injective (fderiv ℝ K θ))
    (period : ∀ θ (j : Fin 5 → ℤ), K (θ + fun i => (j i : ℝ)) = K θ)
    (fibers : ∀ θ θ', K θ = K θ' → ∃ j : Fin 5 → ℤ, θ' = θ + fun i => (j i : ℝ)) :
    PeriodicImage (angles μ k K) := by
  have an θ := angles_analytic k (hol θ) (apart θ)
  refine ⟨an,?_,fun θ j => by rw [angles,period,angles],?_⟩
  · intro θ u v eq
    have der := (recover k).hasFDerivAt.comp θ (an θ).differentiableAt.hasFDerivAt
    rw [recover_angles] at der
    apply rank θ
    rw [der.fderiv]
    exact congrArg (recover k) eq
  · intro θ θ' eq
    apply fibers
    simpa only [← Function.comp_apply (f := recover k) (g := angles μ k K),recover_angles]
      using congrArg (recover k) eq

theorem angles_inside (a : PeriodicImage (angles μ 0 K)) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ range (angles μ k K), ‖z‖ ≤ 1/2 := by
  obtain ⟨R,bd⟩ := a.compact.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2*R) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with k hk
  rintro _ ⟨θ,rfl⟩
  have bound := bd _ (mem_image_of_mem Chart.embed (mem_range_self (f := angles μ 0 K) θ))
  rw [Chart.norm_embed] at bound
  have cost := hN.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  have e := (norm_le_pi_norm _ i).trans bound
  simp [angles,scaled,Real.norm_eq_abs] at e
  simp only [angles,scaled,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  rw [div_le_iff₀ (by positivity)]
  linarith

end ThreeBody.PredictionTarget
