module

public import ThreeBody.PredictionMoving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Transport a graph tangent by differentiating the local
chart conjugacy. Time growth follows from the single-cell flag. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric
open Chart (CZ)

def Aligned (k : ℕ) (x : Z) (D : Frame → CZ) (M : ℝ) : Prop :=
  ∀ u : Z, ∃ y : Frame, y.2.2 = 0 ∧ ‖y‖ ≤ M*‖u‖ ∧
    fderiv ℂ D 0 y = (2:ℂ)^k • fderiv ℝ (regraph k) x u

namespace Moving
variable {μ σ : ℚ} {d k : ℕ} {w : Five} {z : Five → CZ} {R M : ℝ}
    {D : Five → Frame → CZ} {U : ℚ → Five → Frame → Frame}
    (m : Moving μ d w z R M D U)

include m
theorem decode (t : Five) (u : Frame) : ‖fderiv ℂ (D t) 0 u‖ ≤ R⁻¹*‖u‖ := by
  have hol : AnalyticOnNhd ℂ (fun x => D t x - z t) (closedBall 0 R) :=
    fun x hx => (m.hol t x hx).sub analyticAt_const
  have est := Chart.derivative_bound zero_le_one m.pos 1 (by simp) hol
    (fun x hx => m.close t x (by simpa using hx))
  rw [norm_iteratedFDeriv_one, fderiv_sub_const, pow_one, one_mul] at est
  exact ((fderiv ℂ (D t) 0).le_opNorm u).trans (mul_le_mul_of_nonneg_right est (norm_nonneg u))

theorem push_linear (unit : |σ| = 1) (t : Five)
    (diff : DifferentiableAt ℂ (complexStep (masses μ) (σ/2^d)) (z t)) (u : Frame) :
    fderiv ℂ (complexStep (masses μ) (σ/2^d)) (z t) (fderiv ℂ (D t) 0 u) =
    fderiv ℂ (D (t+((σ/2^d:ℚ):ℝ) • w)) 0 (fderiv ℂ (U σ t) 0 u) := by
  let h := σ/2^d
  let t' := t + (h:ℝ) • w
  have eq : complexStep (masses μ) h ∘ D t =ᶠ[𝓝 0] D t' ∘ U σ t := by
    filter_upwards [closedBall_mem_nhds 0 m.pos] with x hx
    exact m.push σ unit t x (by simpa using hx)
  have dD (s) := (m.hol s 0 (mem_closedBall_self m.pos.le)).differentiableAt
  have flag := m.flag σ unit t
  have dU := (flag.hol 0 (mem_closedBall_self (by linarith [m.pos]))).differentiableAt
  have dS : DifferentiableAt ℂ (complexStep (masses μ) h) (D t 0) := m.origin t ▸ diff
  have dT : DifferentiableAt ℂ (D t') (U σ t 0) := by rw [flag.zero]; exact dD _
  have same := eq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ dS (dD _),fderiv_comp _ dT dU,m.origin,flag.zero] at same
  exact DFunLike.congr_fun same u

theorem transport (unit : |σ| = 1)
    (diff : ∀ t, DifferentiableAt ℂ (complexStep (masses μ) (σ/2^d)) (z t))
    (t : Five) (x : Frame) (hx : x.2.2 = 0) (i : ℕ) :
    ‖fderiv ℂ ((complexStep (masses μ) (σ/2^d))^[i]) (z t) (fderiv ℂ (D t) 0 x)‖ ≤
      R⁻¹*((1+i*(M*R⁻¹))*‖x‖) := by
  let h := σ/2^d
  let S := complexStep (masses μ) h
  let p := advanceBy w h t
  let f := fun j => U σ (p j)
  let u := Nat.rec (motive := fun _ => Frame) x (fun j => fderiv ℂ (f j) 0)
  have flags (j) : Flag (f j) R M := m.flag σ unit _
  have point (j) : S^[j] (z t) = z (p j) := by
    induction j with
    | zero => simp [p]
    | succ j ih =>
      have enter := m.push σ unit (p j) 0 (by simpa using m.pos.le)
      dsimp only at enter
      rw [(m.flag σ unit _).zero,m.origin,m.origin] at enter
      rw [Function.iterate_succ_apply',ih,show p (j+1) = p j + (h:ℝ) • w from advance_succ ..]
      exact enter
  have der (j) : DifferentiableAt ℂ (S^[j]) (z t) ∧
      fderiv ℂ (S^[j]) (z t) (fderiv ℂ (D t) 0 x) = fderiv ℂ (D (p j)) 0 (u j) := by
    induction j with
    | zero => simp [p,u]
    | succ j ih =>
      have ds : DifferentiableAt ℂ S (S^[j] (z t)) := by rw [point]; exact diff _
      rw [Function.iterate_succ']
      refine ⟨ds.comp _ ih.1,?_⟩
      rw [fderiv_comp _ ds ih.1,ContinuousLinearMap.comp_apply,ih.2,point,
        show p (j+1) = p j + (h:ℝ) • w from advance_succ ..]
      exact m.push_linear unit _ (diff _) _
  change ‖fderiv ℂ (S^[i]) (z t) (fderiv ℂ (D t) 0 x)‖ ≤ _
  rw [(der i).2]
  exact (m.decode _ _).trans (mul_le_mul_of_nonneg_left
    (Flag.growth (u := u) flags hx (fun _ => rfl) i) (inv_nonneg.mpr m.pos.le))

def slope (R M : ℝ) (d : ℕ) := R⁻¹ * (1+M*R⁻¹) * M * 2^d

theorem tangent (unit : |σ| = 1)
    (diff : ∀ t, DifferentiableAt ℂ (complexStep (masses μ) (σ/2^d)) (z t))
    {t : Five} {x : Z} (atx : z t = (2:ℂ)^k • inputPoint k x)
    (graph : Aligned k x (D t) M) {n i : ℕ} (hi : i ≤ 2^n) :
    Tangent k x (longMap (masses μ) (σ/2^d) k i) (slope R M d) (Chart.horizon d n) := by
  intro u
  obtain ⟨y,zero,size,eq⟩ := graph u
  have est := m.transport unit diff t y zero i
  rw [eq,atx,map_smul] at est
  unfold longMap
  rw [fderiv_comp_smul,smul_apply]
  have hr := m.pos
  have hm := zero_lt_one.trans_le m.size
  have h : (i:ℝ) ≤ 2^n := by exact_mod_cast hi
  apply est.trans
  calc
    _ ≤ R⁻¹*((2^n+2^n*(M*R⁻¹))*(M*‖u‖)) := by
      have : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      gcongr
    _ = _ := by unfold slope Chart.horizon; field_simp

end Moving
end ThreeBody.PredictionTarget
