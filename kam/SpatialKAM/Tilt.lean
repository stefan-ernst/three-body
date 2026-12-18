module

public import ThreeBody.Geometry
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CP (4.8), (A.21)–(A.27), specialized to two planets. A tilt is
parametrized by the Cartesian pair `(q,p)`, never by its argument. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody

abbrev Node := ℝ × ℝ

def sq (w : Node) := w.1 ^ 2 + w.2 ^ 2
def action (w : Node) := sq w / 2
def vertical (a : ℝ) : V3 := ![0, 0, a]

def turn (w : Node) (c s : ℝ) (x : V3) : V3 :=
  let u := w.1 * x 0 + w.2 * x 1
  ![x 0 - w.1 * (c * u + s * x 2),
    x 1 - w.2 * (c * u + s * x 2),
    s * u + (1 - c * sq w) * x 2]

def Rotation (w : Node) (c s : ℝ) := s ^ 2 = 2 * c - c ^ 2 * sq w

theorem turn_add (w : Node) (c s : ℝ) (x y : V3) :
    turn w c s (x + y) = turn w c s x + turn w c s y := by
  funext i
  fin_cases i <;> simp [turn] <;> ring

namespace Rotation
variable {w : Node} {c s : ℝ} (h : Rotation w c s)
include h

theorem undo (x : V3) : turn w c (-s) (turn w c s x) = x := by
  unfold Rotation sq at h
  funext i
  fin_cases i <;> simp [turn, sq]
  · linear_combination w.1 * (w.1 * x 0 + w.2 * x 1) * h
  · linear_combination w.2 * (w.1 * x 0 + w.2 * x 1) * h
  · linear_combination (w.1 ^ 2 + w.2 ^ 2) * x 2 * h

theorem inner (x y : V3) : dot (turn w c s x) (turn w c s y) = dot x y := by
  unfold Rotation sq at h
  simp [dot, turn, sq, Fin.sum_univ_three]
  linear_combination ((w.1 * x 0 + w.2 * x 1) * (w.1 * y 0 + w.2 * y 1) +
    (w.1 ^ 2 + w.2 ^ 2) * x 2 * y 2) * h

theorem length (x : V3) : length3 (turn w c s x) = length3 x := by
  rw [length3, h.inner, length3]

theorem oriented (x y : V3) :
    cross (turn w c s x) (turn w c s y) = turn w c s (cross x y) := by
  unfold Rotation sq at h
  funext i
  fin_cases i <;> simp [turn, sq, cross]
  · linear_combination (w.2 ^ 2 * (x 1 * y 2 - x 2 * y 1) -
      w.1 * w.2 * (x 2 * y 0 - x 0 * y 2)) * h
  · linear_combination (w.1 ^ 2 * (x 2 * y 0 - x 0 * y 2) -
      w.1 * w.2 * (x 1 * y 2 - x 2 * y 1)) * h
  · ring

end Rotation

def coeff (a b r : ℝ) := (2 * b - r) / (4 * (a + b - r) * a)

/-- Magnitude of either transverse angular momentum per unit node.
The opposite signs are applied outside the square root. -/
def transverse (a b r : ℝ) :=
  Real.sqrt ((2 * a - r) * (2 * b - r) * (2 * (a + b) - r) / 8) / (a + b - r)

def outer (g t : ℝ) := Real.sqrt (g - t / 2)

structure Valid (a b : ℝ) (u v : Node) : Prop where
  left : action u < 2 * a
  right : action u < 2 * b
  top : action v < 2 * (a + b - action u)

theorem action_nonneg (w : Node) : 0 ≤ action w := by unfold action sq; positivity

namespace Valid
variable {a b : ℝ} {u v : Node} (h : Valid a b u v)
include h

theorem swap : Valid b a u v := ⟨h.right, h.left, by rw [add_comm b]; exact h.top⟩
theorem ha : 0 < a := by linarith [h.left, action_nonneg u]
theorem hb : 0 < b := h.swap.ha
theorem hg : 0 < a + b - action u := by linarith [h.left, h.right]
theorem rad : 0 < (2 * a - action u) * (2 * b - action u) *
    (2 * (a + b) - action u) / 8 := by
  have h₁ := sub_pos.mpr h.left
  have h₂ := sub_pos.mpr h.right
  have h₃ : 0 < 2 * (a + b) - action u := by linarith [h.hg, h.ha, h.hb]
  positivity
theorem ht : 0 < transverse a b (action u) := div_pos (Real.sqrt_pos.mpr h.rad) h.hg
theorem ho : 0 < outer (a + b - action u) (action v) :=
  Real.sqrt_pos.mpr (by linarith [h.top])

theorem first : Rotation u (coeff a b (action u)) (-(transverse a b (action u) / a)) := by
  unfold Rotation coeff transverse
  rw [neg_sq, div_pow, div_pow, Real.sq_sqrt h.rad.le, show sq u = 2 * action u by
    unfold action; ring]
  have := h.ha
  have := h.hg
  field_simp
  ring

theorem second : Rotation u (coeff b a (action u)) (transverse a b (action u) / b) := by
  have he := h.swap.first
  unfold Rotation transverse at he ⊢
  rwa [neg_sq, add_comm b a, mul_comm (2 * b - action u)] at he

theorem passive : Rotation v (1 / (2 * (a + b - action u)))
    (outer (a + b - action u) (action v) / (a + b - action u)) := by
  unfold Rotation outer
  rw [div_pow, Real.sq_sqrt (by linarith [h.top]), show sq v = 2 * action v by
    unfold action; ring]
  have := h.hg
  field_simp

theorem balance :
    turn u (coeff a b (action u)) (-(transverse a b (action u) / a)) (vertical a) +
    turn u (coeff b a (action u)) (transverse a b (action u) / b) (vertical b) =
      vertical (a + b - action u) := by
  have := h.ha
  have := h.hb
  have := h.hg
  funext i
  fin_cases i <;> simp [turn, vertical, coeff, add_comm b a]
  · field_simp
    ring
  · field_simp
    ring
  · rw [show sq u = 2 * action u by unfold action; ring]
    field_simp
    ring

end Valid
end SpatialKAM.RPS
