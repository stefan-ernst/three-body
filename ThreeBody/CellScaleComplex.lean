module
public import ThreeBody.CellScalePhysical
public import ThreeBody.BoxDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-156. The complex physical graph has zero offsets, even though
the ambient variations used in the source inverse do not. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ R r : ℝ} {k n : ℕ}
    {g : CLaunch → CZ} {θ : Five}

private theorem zero_germ (turn : Turns μ K w)
    (lift : LaunchGerm μ k 0 (K θ) r g) :
    ∀ᶠ y in 𝓝 (Chart.embed (flatten (K θ))), bias (expand k (g y)) = 0 := by
  let x := flatten (K θ)
  have agree (y) (hy : y ∈ closedBall x r) :
      expand k (g (Chart.embed y)) = Chart.embed (reference μ (flatten.symm y)) := by
    rw [lift.real y hy,expand,unscale]
  have eq : expand k (g (Chart.embed x)) = Chart.embed (reference μ (K θ)) := by
    rw [agree _ (mem_closedBall_self lift.pos.le)]
    simp [x]
  have hol : AnalyticAt ℂ (fun y => expand k (g y)) (Chart.embed x) := by
    have h := lift.hol (Chart.embed x) (mem_closedBall_self lift.pos.le)
    unfold expand
    fun_prop
  have hb : AnalyticAt ℂ bias (expand k (g (Chart.embed x))) := by
    rw [eq]
    exact bias_hol (by simpa using turn.nonzero θ)
  apply ambient_identity (f := fun y => bias (expand k (g y))) (g := fun _ => 0)
    (hb.comp (f := fun y => expand k (g y)) hol) analyticAt_const
  filter_upwards [closedBall_mem_nhds x lift.pos] with y hy
  rw [agree _ hy,embed_bias]
  funext e
  simp [reference,graph_bias]

/-- One normalized launch domain; the local time disk and ambient
derivative use the same branch and all mesh indices, including the end. -/
def Disk (μ h : ℚ) (k n : ℕ) (g : CLaunch → CZ) (U : Set CLaunch) (C : ℝ) :=
  ∀ i ≤ 2^n, ∀ t : ℂ, ‖t‖ ≤ 2 →
    let F := localMap (masses μ) h k i t
    AnalyticOnNhd ℂ (F ∘ g) U ∧ AnalyticOnNhd ℂ (fderiv ℂ F ∘ g) U ∧
      ∀ y ∈ U, ‖F (g y)‖ ≤ 2*(2^k+1) ∧ ‖fderiv ℂ F (g y)‖ ≤ C * (2^n)^2

theorem Disk.mono {U V : Set CLaunch} {C E : ℝ} (a : Disk μ h k n g U C)
    (sub : V ⊆ U) (le : C ≤ E) : Disk μ h k n g V E := by
  intro i hi t ht
  obtain ⟨hol,der,bd⟩ := a i hi t ht
  exact ⟨hol.mono sub,der.mono sub,fun y hy =>
    ⟨(bd y (sub hy)).1,(bd y (sub hy)).2.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩⟩

theorem Control.disk (a : Control μ h K w J D P k ρ R)
    (lift : LaunchGerm μ k 0 (K θ) r g) :
    ∃ δ > (0:ℝ), δ ≤ r ∧ ∃ C > (0:ℝ), ∀ n : ℕ,
      Disk μ h k n g (closedBall (Chart.embed (flatten (K θ))) (δ/2^n)) C := by
  obtain ⟨B,hB,_,η,hη,restart⟩ := a.restart
  let p := inputPoint k (reference μ (K θ))
  have sheet : Sheet D k B p := carrier a.atlas hB (mem_range_self θ)
  let x := Chart.embed (flatten (K θ))
  have eq : g x = p := by
    simpa [x,p] using lift.real _ (mem_closedBall_self lift.pos.le)
  obtain ⟨A,U,hU,lip⟩ :=
    ((lift.hol x (mem_closedBall_self lift.pos.le)).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨v,hv,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (zero_germ a.turns lift))
  let δ := min (min v r) (η/2/((A:ℝ)+1))
  have hr := lift.pos
  have pos : 0 < δ := by unfold δ; positivity
  have small : δ ≤ min v r := min_le_left ..
  have cost : (A:ℝ)*δ ≤ η/2 := by
    have u : δ*((A:ℝ)+1) ≤ η/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  let M : ℝ := 2*(2^k+1)
  refine ⟨δ,pos,small.trans (min_le_right ..),M*(η/2)⁻¹,by unfold M; positivity,?_⟩
  intro n i hi t ht F
  let l := 1/(2:ℝ)^n
  have hl : 0 < l := by unfold l; positivity
  have low : l ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  let V := closedBall x (δ/2^n)
  have inc : V ⊆ closedBall x (min v r) :=
    closedBall_subset_closedBall ((div_le_self pos.le (one_le_pow₀ (by norm_num))).trans small)
  have hol : AnalyticOnNhd ℂ g V := lift.hol.mono
    (inc.trans (closedBall_subset_closedBall (min_le_right ..)))
  let u := η/2*l^2
  have hu : 0 < u := by unfold u; positivity
  have localDisk (y) (hy : y ∈ V) :
      let W := closedBall (g y) u
      AnalyticOnNhd ℂ F W ∧ ∀ z ∈ W, ‖F z‖ ≤ M := by
    have mem := sub (closedBall_subset_closedBall (min_le_left ..) (inc hy))
    have near : ‖g y-p‖ ≤ η/2*l := by
      rw [← eq]
      apply (lip.norm_sub_le_of_le mem.1 (sub (mem_closedBall_self hv.le)).1
        (mem_closedBall_iff_norm.mp hy)).trans
      rw [div_eq_mul_one_div δ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right cost hl.le
    have bound (j) (hj : j ≤ i) (z) (hz : z ∈ closedBall (g y) u) :
        ‖longMap (masses μ) h k j z‖ ≤ 2^k := by
      have hdist := mem_closedBall_iff_norm.mp hz
      have thin : u ≤ η/2*l := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have hit : ‖z-p‖ ≤ η*l := (norm_sub_le_norm_sub_add_norm_sub _ (g y) _).trans
        (by linarith)
      have ok := (restart l hl low p sheet).2 z (g y) hit
        (hdist.trans (mul_le_mul_of_nonneg_right (by linarith : η/2 ≤ η) (sq_nonneg l)))
        mem.2 1 (by simp) j (ticks (hj.trans hi))
      simpa only [one_smul,add_sub_cancel,longMap,expand] using ok
    have long := longMap_hol (i := i) a.safe bound
    refine ⟨fun z hz => ?_, fun z hz =>
      joint_bound a.safe ht ((bound i le_rfl z hz).trans (le_add_of_nonneg_right zero_le_one))⟩
    exact (joint_disk a.safe ht (add_le_add_left (bound i le_rfl z hz) 1)).comp
      (f := fun v => (t,longMap (masses μ) h k i v)) (analyticAt_const.prod (long z hz))
  have atY (y) (hy : y ∈ V) := (localDisk y hy).1 _ (mem_closedBall_self hu.le)
  refine ⟨fun y hy => (atY y hy).comp (hol y hy),
    fun y hy => (atY y hy).fderiv.comp (hol y hy),fun y hy => ?_⟩
  obtain ⟨an,bd⟩ := localDisk y hy
  refine ⟨bd _ (mem_closedBall_self hu.le),?_⟩
  have estimate := Chart.derivative_bound (show 0 ≤ M by unfold M; positivity)
    hu 1 (by simp) an bd
  rw [norm_iteratedFDeriv_one,pow_one] at estimate
  apply estimate.trans_eq
  simp [u,l,mul_assoc,mul_comm,mul_left_comm]

end ThreeBody.PredictionTarget.CellScale
