module

public import ThreeBody.Escape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize the two scalar equations as an actual spatial Newtonian solution
and witness shape change using only distances. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape

def triangle (x y : ℝ) : Body → Vec 3 :=
  ![![-x, -y/3, 0], ![x, -y/3, 0], ![0, 2*y/3, 0]]

variable {x y μ t : ℝ}

theorem base_edge (hx : 0 < x) (y : ℝ) :
    separation (triangle x y 0) (triangle x y 1) = 2*x := by
  simp [separation, triangle, Fin.sum_univ_three, ← two_mul, Real.sqrt_sq (by positivity : 0 ≤ 2*x)]

theorem left_edge (x y : ℝ) :
    separation (triangle x y 0) (triangle x y 2) = leg x y := by
  simp [separation, triangle, Fin.sum_univ_three, leg]
  congr 1
  ring

theorem right_edge (x y : ℝ) :
    separation (triangle x y 1) (triangle x y 2) = leg x y := by
  simp [separation, triangle, Fin.sum_univ_three, leg]
  congr 1
  ring

theorem triangle_gravity (μ : ℝ) (hx : 0 < x) (y : ℝ) :
    accel (fun _ => μ) (triangle x y) = triangle (fx μ x y) (fy μ x y) := by
  have hl : 0 < leg x y := by unfold leg; positivity
  funext i k
  fin_cases i <;> simp [accel, Fin.sum_univ_three, base_edge hx, left_edge, right_edge,
    separation_symm (triangle x y 1) (triangle x y 0),
    separation_symm (triangle x y 2) (triangle x y 0),
    separation_symm (triangle x y 2) (triangle x y 1)] <;>
    fin_cases k <;> simp [triangle, fx, fy] <;> field_simp <;> ring

theorem triangle_deriv {a b : ℝ → ℝ} (ha : HasDerivAt a x t) (hb : HasDerivAt b y t)
    (i : Body) (k : Fin 3) :
    HasDerivAt (fun s => triangle (a s) (b s) i k) (triangle x y i k) t := by
  fin_cases i <;> fin_cases k <;> simp [triangle] <;>
    first | exact hasDerivAt_const t 0 | exact ha | exact ha.neg | exact hb.neg.div_const 3 |
      exact (hb.const_mul 2).div_const 3

namespace Flight
variable (f : Flight μ)

def position : Path 3 := fun t => triangle (f.x t) (f.y t)
def velocity : Path 3 := fun t => triangle (f.u t) (f.v t)
def base (t : ℝ) := separation (f.position t 0) (f.position t 1)
def side (t : ℝ) := separation (f.position t 0) (f.position t 2)

theorem x_pos (ht : 0 ≤ t) : 0 < f.x t := lt_of_lt_of_le (by positivity) (f.xb t ht).1
theorem base_eq (ht : 0 ≤ t) : f.base t = 2*f.x t := base_edge (f.x_pos ht) _
theorem side_sq (t : ℝ) : f.side t ^ 2 = f.x t ^ 2 + f.y t ^ 2 := by
  unfold side position
  rw [left_edge, leg, Real.sq_sqrt (by positivity)]

theorem solves (hm : 0 < μ) : Solves (fun _ => μ) (Set.Ici 0) f.position f.velocity where
  positive _ := hm
  apart t ht i j hij := by
    have hx := f.x_pos ht
    have hl : 0 < leg (f.x t) (f.y t) := by unfold leg; positivity
    unfold position
    have lb : 0 < 2 * f.x t := by positivity
    generalize f.x t = x, f.y t = y at *
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | simp [base_edge hx, left_edge, right_edge, hl, lb,
          separation_symm (triangle x y 1) (triangle x y 0),
          separation_symm (triangle x y 2) (triangle x y 0),
          separation_symm (triangle x y 2) (triangle x y 1)]
  velocity t ht i k := triangle_deriv (f.dx t ht) (f.dy t ht) i k
  gravity t ht i k := by
    rw [position, triangle_gravity μ (f.x_pos ht)]
    exact triangle_deriv (f.du t ht) (f.dv t ht) i k

/-- The squared ratio of leg to base is initially 1/2 and strictly larger
at every positive time. Both measurements are intrinsic. -/
theorem changes_shape :
    2 * f.side 0 ^ 2 = f.base 0 ^ 2 ∧ ∀ t > 0, f.base t ^ 2 < 2 * f.side t ^ 2 := by
  constructor
  · rw [f.side_sq, f.base_eq le_rfl, f.x0, f.y0]; norm_num
  intro t ht
  have lt : f.x t < f.y t := by linarith [(f.xb t ht.le).2, f.yb t ht.le]
  rw [f.side_sq, f.base_eq ht.le]
  nlinarith [pow_lt_pow_left₀ lt (f.x_pos ht.le).le (by decide : 2 ≠ 0)]

end Flight
end ThreeBody.Escape
