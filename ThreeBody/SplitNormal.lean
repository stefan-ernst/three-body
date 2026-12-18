module

public import ThreeBody.KickNormal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! TB-135. Homogeneous corrections in the physical displacements
`x = r-1`, `z = relative height` and their rates `y,v`. Both modes
are first order. The reconstructed longitude needs the cubic energy. -/
@[expose] public noncomputable section
namespace ThreeBody.Split
open Kick (Observable D)

def R (x y : ℝ) := x^2 + y^2
def J (z v : ℝ) := v^2 + 6*z^2
def radial (a b : ℝ) := 3/2*a + 41/644*b
def axial (a b : ℝ) := 861/644*a + 753/5152*b

def f (x z : ℝ) := 3*x^2 + 3/7*z^2
def g (x z : ℝ) := 18*x*z
def F (x z : ℝ) := -6*x^3 - 12/7*x*z^2
def G (x z : ℝ) := -36*x^2*z + 9*z^3

def N (P : Observable) (x y z v : ℝ) :=
  deriv (fun t => P x (y+t*f x z) z (v+t*g x z)) 0

def A : Observable := fun x y z v => -1*x^2 - 2*y^2 - 33/161*z^2 - 6/161*v^2
def B : Observable := fun x y z v => 2*x*y + 6/161*v*z
def Z : Observable := fun x y z v => -36/23*v*y - 18/23*x*z
def V : Observable := fun x y z v => 18/23*v*x + 198/23*y*z
def H : Observable := fun x y z v => -1/14*v*z - 3/2*x*y

def A₃ : Observable := fun x y z v =>
  15/644*v^2*x - 59/644*v*y*z + 3/2*x^3 - 3*x*y^2 + 18/23*x*z^2
def B₃ : Observable := fun x y z v => -3/644*v^2*y + 1/28*v*x*z - 3/2*y^3
def Z₃ : Observable := fun x y z v =>
  -753/2576*v^2*z - 117/46*v*x*y + 75/92*x^2*z - 555/92*y^2*z - 3189/2576*z^3
def V₃ : Observable := fun x y z v =>
  -753/5152*v^3 - 333/46*v*y^2 + 18/23*x*y*z
def H₃ : Observable := fun x y z v =>
  3/161*v^2*y + 3/161*v*x*z + 1/2*x^2*y + 1/3*y^3 + 33/322*y*z^2

theorem quadratic (x y z v : ℝ) :
    D A x y z v = B x y z v ∧
    D B x y z v + f x z = -A x y z v ∧
    D Z x y z v = V x y z v ∧
    D V x y z v + g x z = -6*Z x y z v ∧
    3*x^2 - 2*f x z + D H x y z v = -3/2*(R x y + J z v/21) := by
  unfold D A B Z V H f g R J
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,
    deriv_fun_pow,deriv_const,deriv_id'']
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem cubic (x y z v : ℝ) :
    D A₃ x y z v + N A x y z v = B₃ x y z v - radial (R x y) (J z v)*y ∧
    D B₃ x y z v + N B x y z v + F x z = -A₃ x y z v + radial (R x y) (J z v)*x ∧
    D Z₃ x y z v + N Z x y z v = V₃ x y z v - axial (R x y) (J z v)*v ∧
    D V₃ x y z v + N V x y z v + G x z = -6*Z₃ x y z v + 6*axial (R x y) (J z v)*z ∧
    -4*x^3 - 2*F x z + N H x y z v + D H₃ x y z v =
      -3/2*(-2*x^3 - 6/7*x*z^2) := by
  unfold D N A B Z V H A₃ B₃ Z₃ V₃ H₃ f g F G radial axial R J
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,
    deriv_fun_pow,deriv_const,deriv_id'']
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

/-- Equal twice-energy excess does not determine either reduced rate. -/
theorem partition (a b c d : ℝ) (energy : a + b/21 = c + d/21) :
    radial a b - radial c d = 105/644*(a-c) ∧
    axial a b - axial c d = -8925/5152*(a-c) := by
  unfold radial axial
  constructor <;> linarith

end ThreeBody.Split
