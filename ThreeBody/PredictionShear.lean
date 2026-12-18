module

public import ThreeBody.PredictionWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Restrict the derivative to the physical hyperplane of
zero reciprocal errors. Only the sliding component can accumulate. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.Flag
open Metric Filter Topology

variable {R M : ℝ} {f : Frame → Frame} (s : Flag f R M)
include s

theorem slide (a : Sliding) : fderiv ℂ f 0 (a,0) = (a,0) := by
  let L : Sliding →L[ℂ] Frame := ContinuousLinearMap.inl ℂ Sliding (Middle × Offset)
  have eq : f ∘ L =ᶠ[𝓝 0] L := by
    filter_upwards [closedBall_mem_nhds 0 s.pos] with v hv
    exact s.fixed v (by simpa using hv)
  have df := (s.hol 0 (mem_closedBall_self (by linarith [s.pos]))).differentiableAt
  have der := (L.hasFDerivAt (x := 0)).congr_of_eventuallyEq eq
  have df' : DifferentiableAt ℂ f (L 0) := by simpa
  have e := (df'.hasFDerivAt.comp 0 L.hasFDerivAt).unique der
  rw [map_zero] at e
  exact DFunLike.congr_fun e a

theorem shear {x : Frame} (zero : x.2.2 = 0) :
    (fderiv ℂ f 0 x).2 = x.2 ∧
    ‖fderiv ℂ f 0 x‖ ≤ ‖x‖ + (M*R⁻¹)*‖x.2‖ := by
  have pos : ‖(0:Sliding)‖ ≤ R := by simpa using s.pos.le
  have eq : (fderiv ℂ f 0 x).2 = x.2 := Prod.ext (s.middle 0 pos x zero) (s.last 0 pos x)
  refine ⟨eq,?_⟩
  have split : x = (x.1,0) + ((0,x.2):Frame) := by simp
  have hx : fderiv ℂ f 0 x = (x.1,0) + fderiv ℂ f 0 (0,x.2) := by
    conv => lhs; rw [split]
    rw [map_add,s.slide]
  rw [hx]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa using norm_fst_le x)
    (by simpa using! s.linear pos (0,x.2))

omit s in
theorem growth {g : ℕ → Frame → Frame} (flags : ∀ j, Flag (g j) R M)
    {u : ℕ → Frame} (zero : (u 0).2.2 = 0)
    (lin : ∀ j, u (j+1) = fderiv ℂ (g j) 0 (u j)) (i : ℕ) :
    ‖u i‖ ≤ (1+i*(M*R⁻¹))*‖u 0‖ := by
  have hm := zero_le_one.trans (flags 0).size
  have hr := (flags 0).pos
  suffices (u i).2 = (u 0).2 ∧ ‖u i‖ ≤ (1+i*(M*R⁻¹))*‖u 0‖ from this.2
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨eq,bd⟩ := (flags i).shear (x := u i) (by rw [ih.1,zero])
    rw [lin]
    refine ⟨eq.trans ih.1,bd.trans ?_⟩
    rw [ih.1,Nat.cast_succ]
    apply (add_le_add ih.2 (mul_le_mul_of_nonneg_left (norm_snd_le (u 0))
      (by positivity : 0 ≤ M*R⁻¹))).trans
    exact le_of_eq (by ring)

end ThreeBody.PredictionTarget.Flag
