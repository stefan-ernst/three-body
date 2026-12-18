module

public import ThreeBody.ReturnSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity

/-! TB-98. Pack a family of date-wise Taylor expansions into one
analytic function of the state. Only the order is summed; there is
no summability requirement on the date or the prefix index. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget Filter Topology Metric
open scoped NNReal

theorem pack {n : ℕ} {C : ℝ} (pos : 0 ≤ C) (A : ℕ → ℕ → Five [×n]→L[ℝ] Z)
    (cap : ∀ l j, ‖A l j‖ ≤ C) :
    ∃ B : Five [×n]→L[ℝ] Record, ‖B‖ ≤ C ∧ ∀ u j,
      Tendsto (fun l => A l j u) tailFilter (𝓝 (B u j)) := by
  let b (u : Fin n → Five) (j : ℕ) := limUnder tailFilter (fun l => A l j u)
  let K (u : Fin n → Five) := C * ∏ i, ‖u i‖
  have le (l j u) : ‖A l j u‖ ≤ K u :=
    ((A l j).le_opNorm u).trans (mul_le_mul_of_nonneg_right (cap l j) (by positivity))
  have lim (u j) : Tendsto (fun l => A l j u) tailFilter (𝓝 (b u j)) := by
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:Z) (K u)).ultrafilter_le_nhds'
      ((Ultrafilter.of (atTop : Filter ℕ)).map (fun l => A l j u))
      (mem_map.mpr (Eventually.of_forall fun l => mem_closedBall_zero_iff.mpr (le l j u)))
    exact tendsto_nhds_limUnder ⟨z,hz⟩
  have bd (u j) : ‖b u j‖ ≤ K u :=
    le_of_tendsto (lim u j).norm (Eventually.of_forall fun l => le l j u)
  let L : (Fin n → Five) →ₘₗ[ℝ] Record := {
    toFun := fun u => BoundedContinuousFunction.mkOfDiscrete (b u) (K u + K u)
      (fun j k => by rw [dist_eq_norm]; exact (norm_sub_le ..).trans (add_le_add (bd u j) (bd u k)))
    map_update_add' := by
      intro _ u i x y
      ext j : 1
      exact tendsto_nhds_unique_of_eventuallyEq (lim _ j)
        ((lim _ j).add (lim _ j)) (Eventually.of_forall fun l => (A l j).map_update_add u i x y)
    map_update_smul' := by
      intro _ u i r x
      ext j : 1
      exact tendsto_nhds_unique_of_eventuallyEq (lim _ j)
        ((tendsto_const_nhds (x := r)).smul (lim _ j))
        (Eventually.of_forall fun l => (A l j).map_update_smul u i r x) }
  have bound (u) : ‖L u‖ ≤ C * ∏ i, ‖u i‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (bd u)
  exact ⟨L.mkContinuous C bound,L.mkContinuous_norm_le pos bound,lim⟩

theorem series_limit {C a : ℝ} (hc : 0 ≤ C) (ha : 0 < a)
    (A : ℕ → ℕ → FormalMultilinearSeries ℝ Five Z)
    (cap : ∀ l j n, ‖A l j n‖ ≤ C * a^n) :
    ∃ F : Five → Record, AnalyticAt ℝ F 0 ∧ ∀ᶠ u in 𝓝 0, ∀ j,
      Tendsto (fun l => ∑' n, A l j n (fun _ => u)) tailFilter (𝓝 (F u j)) := by
  choose B bd lim using fun n => pack (by positivity : 0 ≤ C * a^n)
    (fun l j => A l j n) (fun l j => cap l j n)
  let p : FormalMultilinearSeries ℝ Five Record := B
  let r : ℝ≥0 := ⟨a⁻¹,by positivity⟩
  have rad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    apply (mul_le_mul_of_nonneg_right (bd n) (by positivity : 0 ≤ (r:ℝ)^n)).trans
    change C * a^n * (a⁻¹)^n ≤ C
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ ha.ne',one_pow,mul_one]
  have hr : 0 < r := by change 0 < a⁻¹; positivity
  have ps := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr : 0 < (r:ENNReal)) rad)
  refine ⟨p.sum,ps.analyticAt,?_⟩
  filter_upwards [ball_mem_nhds (0:Five) (show 0 < (r:ℝ) from hr)] with u hu
  intro j
  have lt : a * ‖u‖ < 1 := by
    apply (lt_div_iff₀' ha).mp
    rw [one_div]
    exact mem_ball_zero_iff.mp hu
  have geom := (summable_geometric_of_lt_one (by positivity) lt).mul_left C
  have t := tendsto_tsum_of_dominated_convergence geom
    (f := fun l n => A l j n (fun _ => u)) (g := fun n => p n (fun _ => u) j)
    (fun n => lim n _ j) (Eventually.of_forall fun l n => by
      have e := (A l j n).le_opNorm (fun _ => u)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
      exact e.trans (by rw [mul_pow,← mul_assoc]; gcongr; exact cap l j n))
  have mem : u ∈ eball (0:Five) p.radius :=
    eball_subset_eball rad (by rw [eball_coe]; exact hu)
  have s := (ps.hasSum mem).map (atTime j) (atTime j).continuous
  rw [zero_add] at s
  exact s.tsum_eq ▸ t

end ThreeBody.ReturnRows.Series
