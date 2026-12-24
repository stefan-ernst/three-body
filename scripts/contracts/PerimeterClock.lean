import EndpointTurn
import ThreeBody.PerimeterClock
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.PerimeterClock
open Set EndpointTurn

variable {m : Fin 3 → ℝ} {q v : History} {a b t e j B l C : ℝ}

def x (m : Fin 3 → ℝ) (q : History) (s : ℝ) :=
  Real.sqrt (Real.sqrt (D m (q s) (q s)))

def F (m : Fin 3 → ℝ) (q v : History) (j e s : ℝ) :=
  (D m (q s) (v s)^2+j) / x m q s^2 - 2*e*x m q s^2

def P (m : Fin 3 → ℝ) (q v : History) (e C l s : ℝ) :=
  D m (q s) (v s) / x m q s * (1 + (Real.log (x m q s^2)-l)/2) +
    C * (D m (q s) (v s) - 2*e*s)

theorem scale (h : newton m (Icc a b) q v) (ht : t ∈ Icc a b)
    (hi : 0 < D m (q t) (q t)) :
    HasDerivAt (x m q) (D m (q t) (v t)/(2*x m q t^3)) t := by
  have di : HasDerivAt (fun r => D m (q r) (q r)) (2*D m (q t) (v t)) t :=
    (ThreeBody.GramNormal.moment ((equations ..).mpr h) ht).1
  have hr := Real.sqrt_pos.mpr hi
  apply ((di.sqrt hi.ne').sqrt hr.ne').congr_deriv
  have hx : 0 < x m q t := Real.sqrt_pos.mpr hr
  change 2*D m (q t) (v t) / (2*Real.sqrt (D m (q t) (q t))) / (2*x m q t) = _
  rw [show x m q t^3 = x m q t * Real.sqrt (D m (q t) (q t)) by
    rw [pow_succ',show x m q t^2 = _ from Real.sq_sqrt hr.le]]
  field_simp

theorem dilation (h : newton m (Icc a b) q v) (ht : t ∈ Icc a b)
    (he : E m (q t) (v t) = e) :
    HasDerivAt (fun s => D m (q s) (v s)) (2*e + U m (q t)) t := by
  rw [← he]
  simpa only [D,E,U,distance,ThreeBody.energy,ThreeBody.VirialClock.potential,
    ThreeBody.LaunchVariation.pair,ThreeBody.dot,ThreeBody.binding,ThreeBody.separation,
    div_eq_mul_inv] using ThreeBody.VirialClock.virial ((equations ..).mpr h) ht

/-- The independent Cartesian equations supply both radial derivatives.
The conserved energy and angular momentum reserve remain explicit. -/
theorem bounds {W : ℝ → ℝ} (h : newton m (Icc a b) q v)
    (energy : ∀ s ∈ Icc a b, E m (q s) (v s) = e)
    (inertia : ∀ s ∈ Icc a b, 0 < D m (q s) (q s))
    (spin : 0 ≤ j)
    (reserve : ∀ s ∈ Icc a b,
      D m (q s) (v s)^2+j ≤ 2*(e+U m (q s))*D m (q s) (q s))
    (left : F m q v j e a ≤ B) (right : F m q v j e b ≤ B)
    (floor : ∀ s ∈ Icc a b, -4*e*x m q s^2 ≤ B)
    (low : ∀ s ∈ Icc a b, l ≤ Real.log (x m q s^2))
    (cost : ∀ s ∈ Icc a b,
      -e * (2 + (Real.log (x m q s^2)-l)/2) ≤ C * U m (q s) * x m q s)
    (clock : ∀ s ∈ Icc a b, HasDerivAt W (U m (q s)/x m q s) s)
    (ht : t ∈ Icc a b) :
    F m q v j e t ≤ B ∧ W b - W a ≤ P m q v e C l b - P m q v e C l a := by
  let d := fun s => D m (q s) (v s)
  have pos (s) (hs : s ∈ Icc a b) : 0 < x m q s :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (inertia s hs))
  have dx (s) (hs : s ∈ Icc a b) :
      HasDerivAt (x m q) (d s/(2*x m q s^3)) s := scale h hs (inertia s hs)
  have dd (s) (hs : s ∈ Icc a b) : HasDerivAt d (2*e + U m (q s)) s :=
    dilation h hs (energy s hs)
  have r (s) (hs : s ∈ Icc a b) :
      d s^2+j ≤ 2*(e+U m (q s))*x m q s^4 := by
    rw [show x m q s^4 = D m (q s) (q s) by
      unfold x
      rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (inertia s hs).le]]
    exact reserve s hs
  exact ⟨ThreeBody.PerimeterClock.ceiling (D := d) (U := fun s => U m (q s))
      (E := e) (j := j) pos dx dd r left right floor ht,
    ThreeBody.PerimeterClock.weighted (D := d) (U := fun s => U m (q s))
      (E := e) (W := W) (C := C) (l := l) pos dx dd
      (fun s hs => (le_add_of_nonneg_right spin).trans (r s hs)) low cost clock
      (ht.1.trans ht.2)⟩

end Review.PerimeterClock
