import ThreeBody.ResonanceLayer
import Mathlib.Tactic.Linarith

namespace Review.Layer
open ThreeBody Set

theorem vertical_cosine {u b : ℝ} (hu : 0 < u) (lt : u < 1)
    (mass : 27*b = 4*u*(1-u)) :
    let m := (2*u+6*b)/(4*u+3)
    let n := 3*m^2+16*u*(1-4*b)/(4*u+3)^2;
    -3*m+9*n/(2*(4-u)) = -32*u*(1-u)/(3*(4-u)*(4*u+3)) :=
  ResonanceLayer.sidebands hu lt mass

theorem restricted_zero {x y : ℝ} (px : 0 < x) (py : 0 < y)
    (hx : 44*x^2 = 39) (hy : 44*y^2 = 5) :
    let v := -2*x^2*y^2/(3*(4-x^2)*(4-y^2))
    let r := -8*x*y^2/(3*(1-2*x^2)*(4-x^2))
    let s := 8*y*x^2/(3*(1-2*y^2)*(4-y^2))
    v < 0 ∧ -2*v < r ∧ -2*v < s ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+3*b = 1/2 ∧ v*a+r*b+s*b = 0 := by
  obtain ⟨hv,hr,hs⟩ := ResonanceLayer.signs px py hx hy
  exact ⟨hv,hr,hs,ResonanceLayer.interior hv (by linarith) (by linarith)⟩

-- No nonzero-amplitude, phase or frequency hypotheses.
theorem constraint {T : ℝ} {x y a b c w : ℝ → ℂ} (e : ℂ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (a t*x t+e*b t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (-a t*y t+e*c t) t)
    (dw : ∀ t ∈ Icc 0 T, HasDerivAt w (b t*y t+x t*c t) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    x t*y t - x 0*y 0 = e*(w t-w 0) :=
  ResonanceLayer.lifted e dx dy dw t ht

theorem critical_gap {a p V U W E δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (energy : E = a*p^2+V) (circle : V^2+U^2 = W^2)
    (gap : δ ≤ |E-W|) (other : δ ≤ |E+W|) :
    δ^2 ≤ a*p^2*|E+V| + U^2 :=
  ResonanceLayer.margin ha hd energy circle gap other

theorem substituted {C a b : ℝ} (hc : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 4*C*a+2*b ≤ 1) (u : ℕ → ℝ) (start : u 0 = 0)
    (step : ∀ j, 0 ≤ u j → u j ≤ 2*C →
      0 ≤ u (j+1) ∧ u (j+1) ≤ C + a*u j^2 + b*u j) (n : ℕ) :
    u n ≤ 2*C :=
  (ResonanceLayer.budget hc ha hb small u start step n).2

theorem cycle_frame {T dT d : ℝ} (ht : 0 < T) (v w : ℝ → ℝ)
    (per : Function.Periodic v T)
    (cycle : ∀ t, w (t+T)+v (t+T)*dT = w t+d) :
    ∃ a b : ℝ → ℝ, Function.Periodic a T ∧ Function.Periodic b T ∧
      ∀ t, w t = a t + t*b t :=
  ResonanceLayer.shear ht v w per cycle

end Review.Layer
