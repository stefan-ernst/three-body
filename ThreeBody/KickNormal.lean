module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! TB-131. First-order corrections in the *squared* relative kick.
The radial displacement has already been scaled by the squared kick,
so its forced response to the vertical oscillator is order one. -/
@[expose] public noncomputable section
namespace ThreeBody.Kick

def forced (z v : ℝ) := (33*z^2 + 6*v^2)/161
def action (z v : ℝ) := v^2 + 6*z^2
def vertical (a z v : ℝ) := 18*(a + forced z v)*z + 9*z^3
def radial (a z v : ℝ) :=
  let x := a + forced z v
  3*x^2 - 12/7*x*z^2 - 15/28*z^4

abbrev Observable := ℝ → ℝ → ℝ → ℝ → ℝ

def D (P : Observable) (a b z v : ℝ) :=
  deriv (fun t => P (a+t*b) (b-t*a) (z+t*v) (v-t*(6*z))) 0

def A : Observable := fun a b z v =>
  -1*a^2 - 11/92*a*v^2 - 6/161*a*z^2 - 2*b^2 + 37/644*b*v*z -
  27126/11327477*v^4 - 99/21413*v^2*z^2 + 9955857/45309908*z^4

def B : Observable := fun a b z v =>
  2*a*b - 25/644*a*v*z + 1/644*b*v^2 - 20070/11327477*v^3*z - 129183/11327477*v*z^3

def Z : Observable := fun a b z v =>
  -18/23*a*z - 36/23*b*v - 87/368*v^2*z - 3189/2576*z^3

def V : Observable := fun a b z v =>
  18/23*a*v + 198/23*b*z - 465/5152*v^3

def H : Observable := fun _ b z v => -2*b + 1/322*z*v

theorem forced_law (a b z v : ℝ) :
    D (fun _ _ s t => forced s t) a b z v = -6/161*z*v ∧
    D (fun _ _ s t => -6/161*s*t) a b z v + forced z v = 3/7*z^2 := by
  unfold D forced
  simp (disch := fun_prop) only [div_eq_mul_inv,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_fun_pow,deriv_const,deriv_id'']
  constructor <;> ring

theorem normalize (a b z v : ℝ) :
    D A a b z v - 12/161*v*vertical a z v =
      B a b z v - 41/644*action z v*b ∧
    D B a b z v + radial a z v + 6/161*z*vertical a z v =
      -A a b z v + 41/644*action z v*a ∧
    D Z a b z v = V a b z v - 753/5152*action z v*v ∧
    D V a b z v + vertical a z v = -6*Z a b z v + 6*(753/5152)*action z v*z ∧
    D H a b z v - 2*(a + forced z v) = -action z v/14 := by
  unfold D A B Z V H radial vertical action forced
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,
    deriv_const,deriv_id'']
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

end ThreeBody.Kick
