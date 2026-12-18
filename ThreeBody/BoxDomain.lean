module

public import ThreeBody.PredictionJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-67. One complex launch neighborhood for the positive physical
lift and all signed mesh maps. `longMap` differentiates in scaled
ambient coordinates; the conversion factor is independent of depth. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

abbrev CLaunch := Fin 12 → ℂ

structure LaunchGerm (μ : ℚ) (k a : ℕ) (x : Relative) (r : ℝ) (g : CLaunch → CZ) : Prop where
  pos : 0 < r
  real : ∀ y ∈ closedBall (flatten x) r,
    g (Chart.embed y) = inputPoint k (reference μ (flatten.symm y))
  hol : AnalyticOnNhd ℂ g (closedBall (Chart.embed (flatten x)) r)
  near : ∀ H : ℝ, 1 ≤ H → ∀ y ∈ closedBall (Chart.embed (flatten x)) (r/H^3),
    dist (g y) (inputPoint k (reference μ x)) ≤ (1/2^a)/H^3/2

theorem launch_germ {μ : ℚ} {x : Relative}
    (apart : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j)) (k a : ℕ) :
    ∃ r g, LaunchGerm μ k a x r g := by
  let z := flatten x
  have analytic : AnalyticAt ℝ (fun y => scaled k (reference μ (flatten.symm y))) z :=
    reference_analytic k (flatten.symm.toContinuousLinearMap.analyticAt z)
      (by simpa [z] using apart)
  obtain ⟨g,hol,eq⟩ := extend_real analytic
  obtain ⟨u,hu,real⟩ := nhds_basis_closedBall.mem_iff.mp eq
  obtain ⟨C,U,hU,lip⟩ := (hol.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨v,hv,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU hol.eventually_analyticAt)
  let r : ℝ := min (min u v) ((1/2^a)/2 / ((C:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have small : r ≤ min u v := min_le_left ..
  have inc := closedBall_subset_closedBall (x := Chart.embed z) (small.trans (min_le_right ..))
  refine ⟨r,g,hr,fun y hy => real (closedBall_subset_closedBall (small.trans (min_le_left ..)) hy),
    fun y hy => (sub (inc hy)).2,?_⟩
  intro H hH y hy
  have hp : 0 < H := zero_lt_one.trans_le hH
  have mem := closedBall_subset_closedBall (div_le_self hr.le (one_le_pow₀ hH)) hy
  have center : g (Chart.embed z) = inputPoint k (reference μ x) := by
    simpa [z,inputPoint] using eq.self_of_nhds
  rw [← center,dist_eq_norm]
  refine (lip.norm_sub_le_of_le (sub (inc mem)).1
    (sub (mem_closedBall_self hv.le)).1 (mem_closedBall_iff_norm.mp hy)).trans ?_
  have bound : r * ((C:ℝ)+1) ≤ (1/2^a)/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  rw [← mul_div_assoc,div_right_comm (1/2^a:ℝ)]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem joint_bound {m : Body → ℚ} {h : ℚ} {R : ℝ} (safe : Cell.Safe m h R)
    {t : ℂ} (ht : ‖t‖ ≤ 2) {x : CZ} (small : ‖x‖ ≤ R) :
    ‖joint m h (t,x)‖ ≤ 2*R := by
  have hr := zero_le_one.trans safe.1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have bd := joint_term safe (y := (t,x)) ht small i
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/4) (by norm_num)
  have abs := (geo.mul_left R).of_nonneg_of_le (fun _ => norm_nonneg _) bd
  apply ((norm_tsum_le_tsum_norm abs).trans (abs.tsum_le_tsum bd (geo.mul_left R))).trans_eq
  rw [geo.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

def localMap (m : Body → ℚ) (h : ℚ) (k i : ℕ) (t : ℂ) (u : CZ) : CZ :=
  joint m h (t,longMap m h k i u)

theorem LaunchGerm.disk {μ h : ℚ} {x : Relative} {k a d n i : ℕ} {r : ℝ}
    {g : CLaunch → CZ} (lift : LaunchGerm μ k a x r g) {G : Set Z} {C : ℝ}
    (stable : StableAt (masses μ) h k d n a (reference μ x) G C)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (hi : i ≤ 2^n)
    (hH : 1 ≤ Chart.horizon d n) {t : ℂ} (ht : ‖t‖ ≤ 2) :
    let D := closedBall (Chart.embed (flatten x)) (r / Chart.horizon d n ^ 3)
    let F := localMap (masses μ) h k i t
    let M : ℝ := 2*(2^k+1)
    AnalyticOnNhd ℂ (F ∘ g) D ∧ AnalyticOnNhd ℂ (fderiv ℂ F ∘ g) D ∧
    ∀ y ∈ D, ‖F (g y)‖ ≤ M ∧ ‖fderiv ℂ F (g y)‖ ≤ M * (Chart.radius a d n / 2)⁻¹ := by
  intro D F M
  let S := closedBall (inputPoint k (reference μ x)) (Chart.radius a d n)
  have ref : scaled k (reference μ x) ∈ G := stable.along 0 (Nat.zero_le _)
  have cap := stable.center ref hi
  have hol : AnalyticOnNhd ℂ F S := by
    intro z hz
    have long := longMap_hol (i := i) safe (fun j hj => stable.center ref (hj.trans hi))
    exact (joint_disk safe ht (add_le_add_left (cap z hz) 1)).comp
      (f := fun u => (t,longMap (masses μ) h k i u)) (analyticAt_const.prod (long z hz))
  have cap' (z) (hz : z ∈ S) : ‖F z‖ ≤ M :=
    joint_bound safe ht ((cap z hz).trans (le_add_of_nonneg_right zero_le_one))
  have rad := Chart.radius_pos a d n
  have room (y) (hy : y ∈ D) : closedBall (g y) (Chart.radius a d n/2) ⊆ S := by
    apply closedBall_subset_closedBall'
    have near : dist (g y) (inputPoint k (reference μ x)) ≤ Chart.radius a d n/2 :=
      lift.near _ hH y hy
    linarith
  have maps (y) (hy : y ∈ D) := room y hy (mem_closedBall_self (by positivity))
  have germ : AnalyticOnNhd ℂ g D := lift.hol.mono
    (closedBall_subset_closedBall (div_le_self lift.pos.le (one_le_pow₀ hH)))
  refine ⟨fun y hy => (hol _ (maps y hy)).comp (germ y hy),
    fun y hy => (hol.fderiv _ (maps y hy)).comp (germ y hy),fun y hy => ⟨cap' _ (maps y hy),?_⟩⟩
  simpa only [norm_iteratedFDeriv_one,pow_one] using
    Chart.derivative_bound (show 0 ≤ M by unfold M; positivity)
      (by positivity : 0 < Chart.radius a d n/2) 1 (by simp)
      (hol.mono (room y hy)) (fun z hz => cap' z (room y hy hz))

/-- After any displacement of the anchor by one cell, a disk growing
like `H²` still fits. Its lower bound is fixed before the precision. -/
theorem normalized_room {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∀ᶠ B : ℕ in atTop, let H : ℝ := 2^(B/5)
      let R := (r/2)*2^B/H^3
      A ≤ R ∧ (r/2)*H^2 ≤ R ∧
      ∀ x y : CLaunch, dist y x ≤ 1/2^B → ∀ z : CLaunch, ‖z‖ ≤ R →
        y + ((1:ℂ)/2^B) • z ∈ closedBall x (r/H^3) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 A / (r/2)) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (5*m)] with B hB
  intro H R
  have hp : 0 < H := by unfold H; positivity
  have big : max 1 A ≤ r/2 * H^2 := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    unfold H
    rw [← pow_mul]
    exact hm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have le : (r/2)*H^2 ≤ R := by
    rw [show R = _ from rfl,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold H
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨(le_max_right ..).trans (big.trans le),le,?_⟩
  intro x y hxy z hz
  rw [mem_closedBall_iff_norm,add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_div,norm_one,norm_pow,Complex.norm_ofNat]
  have unit := (le_max_left ..).trans (big.trans le)
  refine (add_le_add (mem_closedBall_iff_norm.mp hxy)
    (mul_le_mul_of_nonneg_left hz (by positivity))).trans ?_
  apply (add_le_add_left (show (1:ℝ)/2^B ≤ 1/2^B*R from
    le_mul_of_one_le_right (by positivity) unit) _).trans_eq
  unfold R
  field_simp
  ring

end ThreeBody.PredictionTarget
