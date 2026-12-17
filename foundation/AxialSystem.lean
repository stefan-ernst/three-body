module

public import AxialCorrection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Physical time, half the inner separation r, axial height z and
side d. The two velocity coordinates are v and w. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial

structure Reduced (b : ℝ) (r v z w d : ℝ → ℝ) : Prop where
  r0 : r 0 = 1
  v0 : v 0 = 0
  z0 : z 0 = 0
  w0 : w 0 = b
  pos : ∀ t, 0 < r t
  side : ∀ t, 0 < d t
  sq : ∀ t, d t ^ 2 = r t ^ 2 + z t ^ 2
  hr : ∀ t, HasDerivAt r (v t) t
  hz : ∀ t, HasDerivAt z (w t) t
  hv : ∀ t, HasDerivAt v (1/(r t)^3 - 1/(7*(r t)^2) - 6*r t/(7*(d t)^3)) t
  hw : ∀ t, HasDerivAt w (-2*z t/(d t)^3) t

def prediction (b t : ℝ) :=
  1 + b^2/392 * (175 - 144*Real.cos t - 31*Real.cos (2*Real.sqrt 2*t))

end ThreeBody.Foundation.Axial
