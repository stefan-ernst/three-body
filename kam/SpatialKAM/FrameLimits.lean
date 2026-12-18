module

public import SpatialKAM.AnalyticTilt
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.AsymptoticEntries.Projector
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Birkhoff.BetaAvg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rates needed to pass from the unit-orbit Hessian to the secular
frame. Only products of frame entries occur, with no eigenvector signs. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary Gram Projected Real Filter Topology Asymptotics

def c (r : ℝ) := col (path r) 0 0
def s (r : ℝ) := col (path r) 0 1
def mode (r : ℝ) := SecularForm.laplaceDef (3/2) 1 (r^2) / r^2

theorem second (r : ℝ) : col (path r) 1 0 = -s r ∧ col (path r) 1 1 = c r := by
  have h := p11cB_frame_eq unitPlanets (unitPlanets.axes (path r))
  exact ⟨congrFun (congrFun h 0) 1,congrFun (congrFun h 1) 1⟩

theorem right : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem square : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using right.pow 2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using sq_pos_of_pos hr

private theorem ratio {f : ℝ → ℝ} {k : ℝ} (hk : 1 < k)
    (hf : f =O[𝓝[>] 0] fun a : ℝ => a ^ k) :
    Tendsto (fun r : ℝ => f (r^2) / r^2) (𝓝[>] 0) (𝓝 0) := by
  have h := p11cAe_div (r := k-1) (f := f) (by rw [sub_add_cancel]; exact hf)
  have hp : ContinuousAt (fun a : ℝ => a ^ (k-1)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
  have ht : Tendsto (fun a : ℝ => a ^ (k-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : k-1 ≠ 0)] using hp.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact (h.trans_tendsto ht).comp square

theorem mode_limit : Tendsto mode (𝓝[>] 0) (𝓝 (3/2)) := by
  have h := (ratio (by norm_num) p11cAe_b1).add_const (3/2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [small] with r hr
  rw [mode,p11c_laplace_eq_laplace_def]
  have := hr.1
  field_simp
  ring

theorem frame_limits :
    Tendsto (fun r => c r ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => s r ^ 2 / r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => c r * s r / √r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨he,hl,hp,_⟩ := as_pi unitPlanets unit_valid
  have hq := ratio (by norm_num) hp
  have hx := ratio (by norm_num) hl
  have h₁ : Tendsto (fun r => s r ^ 2 / r) (𝓝[>] 0) (𝓝 0) := by
    have ht := hq.mul right
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards [small] with r hr
    rw [← path_axes,projector hr.2.2]
    change s r ^ 2 / r^2 * r = _
    have := hr.1
    field_simp
  refine ⟨?_,h₁,?_⟩
  · have ht := (h₁.mul right).const_sub 1
    rw [zero_mul,sub_zero] at ht
    apply ht.congr'
    filter_upwards [small,square.eventually he] with r hr h
    have e := h.2.2.2
    rw [← path_axes,projector hr.2.2] at e
    have := hr.1
    rw [div_mul_cancel₀ _ this.ne']
    exact e.symm
  · have ht := hx.mul (right.mul right.sqrt)
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards [small] with r hr
    rw [← path_axes,projector hr.2.2]
    change c r * s r / r^2 * (r * √r) = _
    have := hr.1
    field_simp
    rw [sq_sqrt this.le]

end SpatialKAM.RPS.Hierarchy
