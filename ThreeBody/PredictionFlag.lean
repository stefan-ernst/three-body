module

public import ThreeBody.PredictionOffset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. A one-step triangular derivative suffices. Expand around
the *current* phase, so the quadratic remainder sees only normal errors. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Metric

abbrev Sliding := Fin 8 → ℂ
abbrev Middle := Fin 10 → ℂ
abbrev Offset := Fin 3 → ℂ
abbrev Frame := Sliding × Middle × Offset

/-- Eight phase and translation directions, ten physical normal
directions, and three independent reciprocal errors. -/
structure Flag (f : Frame → Frame) (R M : ℝ) : Prop where
  pos : 0 < R
  size : 1 ≤ M
  hol : AnalyticOnNhd ℂ f (closedBall 0 (2*R))
  bound : ∀ x ∈ closedBall (0:Frame) (2*R), ‖f x‖ ≤ M
  fixed : ∀ a : Sliding, ‖a‖ ≤ R → f (a,0) = (a,0)
  last : ∀ a : Sliding, ‖a‖ ≤ R → ∀ x, (fderiv ℂ f (a,0) x).2.2 = x.2.2
  middle : ∀ a : Sliding, ‖a‖ ≤ R → ∀ x, x.2.2 = 0 →
    (fderiv ℂ f (a,0) x).2.1 = x.2.1

namespace Flag
variable {f : Frame → Frame} {R M : ℝ} (s : Flag f R M)

def cost (R M : ℝ) := 1 + M*R⁻¹ + 2*M*R⁻¹^2

theorem cost_ge (hr : 0 < R) (hm : 1 ≤ M) : 1 ≤ cost R M := by
  have := zero_le_one.trans hm
  unfold cost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

include s
theorem zero : f 0 = 0 := s.fixed 0 (by simpa using s.pos.le)

theorem linear {a : Sliding} (ha : ‖a‖ ≤ R) (x : Frame) :
    ‖fderiv ℂ f (a,0) x‖ ≤ (M*R⁻¹)*‖x‖ := by
  have sub : closedBall ((a,0):Frame) R ⊆ closedBall 0 (2*R) :=
    closedBall_subset_closedBall' (by simp [two_mul,ha])
  have bound := Chart.derivative_bound (zero_le_one.trans s.size) s.pos 1
    (by simp : (1:ℕ)*R ≤ R) (s.hol.mono sub) (fun y hy => s.bound y (sub hy))
  rw [norm_iteratedFDeriv_one,pow_one] at bound
  exact ((fderiv ℂ f (a,0)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

theorem step {a : Sliding} {y : Middle × Offset} (ha : ‖a‖ ≤ R)
    (hy : ‖y‖ ≤ R/2) (hy' : ‖y‖ ≤ 1) :
    ‖(f (a,y)).1‖ ≤ ‖a‖ + cost R M * ‖y‖ ∧
    ‖(f (a,y)).2.1‖ ≤ ‖y.1‖ + cost R M * (‖y.2‖ + ‖y‖^2) ∧
    ‖(f (a,y)).2.2‖ ≤ ‖y.2‖ + cost R M * ‖y‖^2 := by
  have hr := s.pos
  have hm := zero_le_one.trans s.size
  let D := fderiv ℂ f ((a,0):Frame)
  let w : Frame := (0,y)
  let e := f (a,y) - (a,0) - D w
  have tail : ‖e‖ ≤ 2*M*R⁻¹^2 * ‖y‖^2 := by
    by_cases h : y = 0
    · have wz : w = 0 := by rw [show w = (0,y) from rfl,h]; rfl
      simp [e,wz,h,s.fixed a ha]
    have sub : closedBall ((a,0):Frame) R ⊆ closedBall 0 (2*R) :=
      closedBall_subset_closedBall' (by simp [two_mul,ha])
    have est := quadratic_tail hr hm (s.hol.mono sub) (fun z hz => s.bound z (sub hz))
      (v := w) (div_pos (norm_pos_iff.mpr h) hr)
      ((div_le_iff₀ hr).mpr (by linarith)) (by simp [w,div_mul_cancel₀ _ hr.ne'])
    have eq : ((a,0):Frame) + w = (a,y) := by simp [w]
    rw [eq,s.fixed a ha,div_eq_mul_inv,mul_pow] at est
    exact est.trans_eq (by ring)
  have split : D w = D (0,y.1,0) + D (0,0,y.2) := by rw [← map_add]; simp [w]
  have mid : (D w).2.1 = y.1 + (D (0,0,y.2)).2.1 := by
    rw [split,Prod.snd_add,Prod.fst_add,s.middle a ha _ rfl]
  have last : (D w).2.2 = y.2 := s.last a ha w
  have lead : ‖(D w).1‖ ≤ M*R⁻¹*‖y‖ :=
    (norm_fst_le _).trans (by simpa [w] using s.linear ha w)
  have shear : ‖(D (0,0,y.2)).2.1‖ ≤ M*R⁻¹*‖y.2‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (by simpa using s.linear ha (0,0,y.2)))
  have eq : f (a,y) = (a,0) + D w + e := by simp [e,sub_sub]
  have coeff : 2*M*R⁻¹^2 ≤ cost R M := le_add_of_nonneg_left (by positivity)
  have midcost : M*R⁻¹ ≤ cost R M :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [eq]
  simp only [Prod.fst_add,Prod.snd_add,mid,last,zero_add]
  refine ⟨?_,?_,?_⟩
  · apply (norm_add_le _ _).trans
    have small := mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg y) hy'
      (by decide : 2 ≠ 0)) (by positivity : 0 ≤ 2*M*R⁻¹^2)
    unfold cost
    linarith [norm_add_le a (D w).1,(norm_fst_le e).trans tail,norm_nonneg y]
  · apply (norm_add_le _ _).trans
    linarith [norm_add_le y.1 (D (0,0,y.2)).2.1,norm_fst_le e.2,norm_snd_le e,
      mul_le_mul_of_nonneg_right midcost (norm_nonneg y.2),
      mul_le_mul_of_nonneg_right coeff (sq_nonneg ‖y‖)]
  · exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_snd_le _).trans
      ((norm_snd_le _).trans (tail.trans (mul_le_mul_of_nonneg_right coeff (sq_nonneg _))))))

end Flag
end ThreeBody.PredictionTarget
