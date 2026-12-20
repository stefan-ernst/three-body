import ThreeBody.SaddleEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Review.SaddleEnds
open Set Real ThreeBody

-- No assumption on the shooting map. Compare two solutions with
-- initial agreement in all but the expanding component.
theorem endpoints {d : ℕ} {T l : ℝ} (ht : 0 ≤ T) (hl : 0 < l)
    (x X : ℝ → ℝ) (y Y : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r : ℝ → Fin d → ℝ)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (z : y 0 = Y 0)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s-X s) (l*(x t-X t)+f t) t)
    (dy : ∀ t ∈ Icc 0 T, ∀ i,
      HasDerivAt (fun s => y s i-Y s i) (-a i*(y t i-Y t i)+r t i) t)
    (G g : ℝ → ℝ) (dg : ∀ t ∈ Icc 0 T, HasDerivAt G (g t) t)
    (budget : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ G t-G 0 ≤ 1/8)
    (row : ∀ t ∈ Icc 0 T, |f t| ≤ g t * max |x t-X t| ‖y t-Y t‖)
    (rest : ∀ t ∈ Icc 0 T, ∀ i,
      |r t i| ≤ (a i+l)*max |x t-X t| ‖y t-Y t‖ / 2)
    (order : X T ≤ x T) :
    5*(x T-X T)/6 ≤ exp (l*T)*(x 0-X 0) ∧
    exp (l*T)*(x 0-X 0) ≤ 7*(x T-X T)/6 ∧
    ∀ t ∈ Icc 0 T, exp (l*(T-t))*max |x t-X t| ‖y t-Y t‖ ≤ 4*(x T-X T)/3 := by
  obtain ⟨w,b⟩ := ThreeBody.SaddleEnds.secant ht hl (fun t => x t-X t) f
    (fun t => y t-Y t) r a ha (by simp [z]) dx dy G g dg budget row rest
  rw [abs_of_nonneg (sub_nonneg.mpr order)] at w b
  exact ⟨by linarith [abs_le.mp w],by linarith [abs_le.mp w],b⟩

theorem inverse {u v a b w ε : ℝ} (sec : |(a-b)-(u-v)| ≤ |u-v|/6)
    (target : |a-w| ≤ ε) (trial : |b-w| ≤ ε) : |u-v| ≤ 12*ε/5 :=
  ThreeBody.SaddleEnds.invert sec target trial

theorem overlap {u v a b ε l T : ℝ}
    (sec : |exp (l*T)*(a-b)-(u-v)| ≤ |u-v|/6)
    (coarse : 7*|u-v| ≤ 12*ε*exp (l*T)) :
    ∃ w : ℝ, |a-w| ≤ ε ∧ |b-w| ≤ ε :=
  ThreeBody.SaddleEnds.ambiguous sec coarse

theorem exit_log {d u v x b l S : ℝ} (hd : 0 < d) (exit : |u| = d)
    (ref : |v| ≤ d/4)
    (width : |exp (l*S)*(x-b)-(u-v)| ≤ |u-v|/6) :
    x ≠ b ∧ |log (d/|x-b|)-l*S| ≤ log 2 := by
  obtain ⟨nz,h⟩ := ThreeBody.SaddleEnds.face hd exit ref width
  exact ⟨sub_ne_zero.mp nz,h⟩

theorem earlier (l T S x b : ℝ) :
    exp (log (1+exp (l*T)*|x-b|) - l*(T-S)) - exp (-(l*(T-S))) =
      exp (l*S)*|x-b| :=
  ThreeBody.SaddleEnds.subdate l T S (x-b)

end Review.SaddleEnds
