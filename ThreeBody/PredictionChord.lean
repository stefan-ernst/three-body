module

public import ThreeBody.PredictionStep
public import ThreeBody.PredictionDrift
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Project launch chords onto the physical graph at the
reference. Only the first variation along that graph is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology
open Chart (CZ)

def inputPoint (k : ℕ) (x : Z) := Chart.embed (scaled k x)

def regraph (k : ℕ) (x : Z) := inputPoint k (graph (pos x) (vel x))

theorem regraph_fix (k : ℕ) (x v : Body → Vec 3) :
    regraph k (graph x v) = inputPoint k (graph x v) := rfl

theorem regraph_smooth (k : ℕ) {x : Z}
    (apart : ∀ i j : Body, i ≠ j → 0 < separation (pos x i) (pos x j)) :
    ContDiffAt ℝ 2 (regraph k) x := by
  refine contDiffAt_pi' fun i => ?_
  have coord : ContDiffAt ℝ 2 (fun z => graph (pos z) (vel z) i) x := by
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e)
    · simp only [graph,physical,pos]; fun_prop
    · simp only [graph,physical,vel]; fun_prop
    have gap := apart (left e) (right e) (by fin_cases e <;> decide)
    simp only [graph]
    apply ContDiffAt.inv (f := fun z => separation (pos z (left e)) (pos z (right e))) _ gap.ne'
    unfold separation at *
    refine ContDiffAt.sqrt ?_ ?_
    · unfold pos
      fun_prop
    · exact (Real.sqrt_pos.mp gap).ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (coord.div_const _)

theorem graph_bend (k : ℕ) {x : Z}
    (apart : ∀ i j : Body, i ≠ j → 0 < separation (pos x i) (pos x j)) :
    ∃ D ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ y : Z, ‖y-x‖ ≤ δ →
      ‖regraph k y - regraph k x - fderiv ℝ (regraph k) x (y-x)‖ ≤ D * ‖y-x‖^2 := by
  have smooth := regraph_smooth k apart
  obtain ⟨D,U,hU,lip⟩ := (smooth.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (smooth.eventually (by norm_num)))
  refine ⟨D,D.coe_nonneg,δ,hδ,fun y hy => ?_⟩
  let S := closedBall x ‖y-x‖
  have inc : S ⊆ closedBall x δ := closedBall_subset_closedBall hy
  have start : x ∈ S := mem_closedBall_self (norm_nonneg _)
  have stop : y ∈ S := mem_closedBall_iff_norm.mpr le_rfl
  rw [sq,← mul_assoc]
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le' _ _ start stop
  · exact fun z hz => (show ContDiffAt ℝ 2 (regraph k) z from
      (sub (inc hz)).2).differentiableAt (by norm_num)
  · exact fun z hz => lip.norm_sub_le_of_le (sub (inc hz)).1 (sub (inc start)).1
      (mem_closedBall_iff_norm.mp hz)

/-- The linear estimate is at the reference only, on physical data.
Neither reciprocal offsets nor a rounded launch enter this hypothesis. -/
def Tangent (k : ℕ) (x : Z) (f : CZ → CZ) (C H : ℝ) : Prop :=
  ∀ u : Z, ‖fderiv ℂ f (inputPoint k x) (fderiv ℝ (regraph k) x u)‖ ≤ C * H * ‖u‖

theorem graph_drift {k : ℕ} {x y : Z} {f : CZ → CZ} {H S M A L C D : ℝ}
    (hH : 1 ≤ H) (h5 : H^5 ≤ S) (hm : 0 ≤ M) (ha : 0 < A) (hl : 0 < L)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (room : 2*A*L ≤ H^2)
    (hol : AnalyticOnNhd ℂ f (closedBall (inputPoint k x) ((1/A)/H^3)))
    (bd : ∀ z ∈ closedBall (inputPoint k x) ((1/A)/H^3), ‖f z‖ ≤ M)
    (near : ‖y-x‖ ≤ L/S)
    (bend : ‖inputPoint k y - inputPoint k x - fderiv ℝ (regraph k) x (y-x)‖ ≤ D * ‖y-x‖^2)
    (tan : Tangent k x f C H) :
    ‖f (inputPoint k y) - f (inputPoint k x)‖ ≤
      driftCost M A L (D*L^2+C*L) * H/S := by
  have hp := zero_lt_one.trans_le hH
  have hs := (pow_pos hp 5).trans_le h5
  have chord : ‖inputPoint k y - inputPoint k x‖ ≤ L/S := by
    rw [inputPoint,inputPoint,← Chart.embed_sub,Chart.norm_embed]
    exact (Chart.scaled_dist k y x).trans near
  have off : ‖inputPoint k y - inputPoint k x - fderiv ℝ (regraph k) x (y-x)‖ ≤
      (D*L^2+C*L)/S^2 := by
    apply (bend.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) near _) hd)).trans
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have lin : ‖fderiv ℂ f (inputPoint k x) (fderiv ℝ (regraph k) x (y-x))‖ ≤
      (D*L^2+C*L)*H/S := by
    apply ((tan _).trans (mul_le_mul_of_nonneg_left near (by positivity))).trans
    rw [← mul_div_assoc,mul_right_comm]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  simpa only [add_sub_cancel] using
    chord_bound hH h5 hm ha hl (by positivity) room hol bd chord off lin

end ThreeBody.PredictionTarget
