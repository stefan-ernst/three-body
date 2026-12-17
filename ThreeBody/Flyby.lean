module

public import ThreeBody.SpatialResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite condition on the free lines, not a test on a solution.
Each pair may use its own separating plane. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape.Power

structure Corridor (a : Input) (R B : ℝ) : Prop where
  radius : 0 < R
  wide : R ≤ B
  positive : ∀ i, 0 < a.m i
  small : ∑ i, a.m i < R^3/64
  support : ∀ i j, i ≠ j → ∃ d : V3, (∑ k, |d k|) ≤ 1 ∧
    R < dot d (a.p j-a.p i) ∧ 5*R < dot d (a.v j-a.v i)
  upper : ∀ i j k, |a.p j k-a.p i k| ≤ B/4 ∧ |a.v j k-a.v i k| ≤ 5*B/4

def line (a : Input) (t : ℝ) : Triple :=
  fun i k => (a.p i k + t*a.v i k)/U t

-- Only the masses and the center enter the TB-29 force estimates.
def shell (a : Input) (t : ℝ) : Input :=
  ⟨a.m,line a t, (5:ℝ) • line a t⟩

variable {a : Input} {R B t : ℝ} {p : Triple}
namespace Corridor
variable (h : Corridor a R B)
include h

theorem atLine (ht : 0 ≤ t) : Admits (shell a t) R := by
  have r := h.radius
  refine ⟨r,h.positive,h.small,?_,fun i k => by simp [shell]; positivity⟩
  intro i j ij
  obtain ⟨d,hd,hp,hv⟩ := h.support i j ij
  have l : R < dot d (line a t j-line a t i) := by
    have eq : dot d (line a t j-line a t i) =
        (dot d (a.p j-a.p i)+t*dot d (a.v j-a.v i))/U t := by
      simp only [dot,line,Pi.sub_apply,Fin.sum_univ_three]
      ring
    rw [eq,lt_div_iff₀ (Escape.Power.up ht)]
    unfold U
    linarith [mul_le_mul_of_nonneg_left hv.le ht]
  change ∃ k, R < |line a t j k-line a t i k|
  by_contra! bad
  apply l.not_ge
  apply le_trans (b:=(∑ k, |d k|)*R) _ (by simpa using mul_le_mul_of_nonneg_right hd r.le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bad k) (abs_nonneg _)

theorem lengths (ht : 0 ≤ t) (hp : ‖lift p-lift (line a t)‖ ≤ R/80)
    (i j : Body) (ij : i ≠ j) :
    R/2 ≤ separation (p i) (p j) ∧ separation (p i) (p j) ≤ B := by
  have r := h.radius
  have b := r.trans_le h.wide
  have m := ((h.atLine ht).size (p:=lift p) (hp.trans (by linarith)) ij).1
  have l : 0 ≤ separation (p i) (p j) := Real.sqrt_nonneg _
  rw [realRoot,Complex.norm_of_nonneg l] at m
  refine ⟨by nlinarith,Real.sqrt_le_iff.mpr ⟨b.le,?_⟩⟩
  have diff (u : Body) (k : Fin 3) : |p u k-line a t u k| ≤ R/80 := by
    simpa [lift,← Complex.ofReal_sub,Real.norm_eq_abs] using
      (entry _ u k).trans hp
  have sq (k : Fin 3) : (p j k-p i k)^2 ≤ (B/2)^2 := by
    obtain ⟨x,y⟩ := h.upper i j k
    have d : |line a t j k-line a t i k| ≤ B/4 := by
      unfold line
      rw [← sub_div,abs_div,abs_of_pos (Escape.Power.up ht),div_le_iff₀ (Escape.Power.up ht)]
      obtain ⟨x₁,x₂⟩ := abs_le.mp x
      obtain ⟨y₁,y₂⟩ := abs_le.mp y
      unfold U
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left y₁ ht,mul_le_mul_of_nonneg_left y₂ ht]
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (diff j k),abs_le.mp (diff i k),abs_le.mp d,h.wide]
  rw [Fin.sum_univ_three]
  nlinarith [sq 0,sq 1,sq 2]

end Corridor
end ThreeBody.Spatial.Flyby
