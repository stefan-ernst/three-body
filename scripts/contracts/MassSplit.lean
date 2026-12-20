import ThreeBody.MassSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Review.MassSplit
open MeasureTheory Filter Set

-- Horizontal physical jet x,y,u,v. Use the two projections of the
-- second coordinate directly, without the cleared polynomial.
theorem edge (x y u v z w : ℝ) {D : Set ℝ} (many : D.Infinite)
    (split : ∀ s ∈ D, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ a ≠ b ∧
      16*a*b = 27-s^2 ∧
      let y₂ := -2*u+s*x/4+9*y/4
      let y₃ := -7*v/4-3*x/2+s*(u-2*y)/4
      let amp := fun r t => ((y₂+t*y)^2+(y₃+t*v)^2/r)/(t-r)^2
      8*(3+a)/(4*a+3)*amp a b + 8*(3+b)/(4*b+3)*amp b a = (z^2+w^2)/2) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0 := by
  have h := ThreeBody.MassSplit.restricted x y u v ((z^2+w^2)/2) many (by
    intro s hs
    obtain ⟨a,b,ha,hb,sum,ne,prod,eq⟩ := split s hs
    refine ⟨a,b,ha,hb,sum,prod,?_⟩
    dsimp only at eq ⊢
    rw [show s*x-8*u+13*y-4*a*y = 4*(-2*u+s*x/4+9*y/4+b*y) by
          linear_combination -4*y*sum,
        show s*x-8*u+13*y-4*b*y = 4*(-2*u+s*x/4+9*y/4+a*y) by
          linear_combination -4*y*sum,
        show s*(u-2*y)-6*x-3*v-4*a*v = 4*(-7*v/4-3*x/2+s*(u-2*y)/4+b*v) by
          linear_combination -4*v*sum,
        show s*(u-2*y)-6*x-3*v-4*b*v = 4*(-7*v/4-3*x/2+s*(u-2*y)/4+a*v) by
          linear_combination -4*v*sum]
    rw [show (b-a)^2 = (a-b)^2 by ring] at eq
    have nz := sub_ne_zero.mpr ne
    calc
      _ = 16*(a-b)^2 * (8*(3+a)/(4*a+3) *
          (((-2*u+s*x/4+9*y/4+b*y)^2+(-7*v/4-3*x/2+s*(u-2*y)/4+b*v)^2/a)/(a-b)^2) +
          8*(3+b)/(4*b+3) *
          (((-2*u+s*x/4+9*y/4+a*y)^2+(-7*v/4-3*x/2+s*(u-2*y)/4+a*v)^2/b)/(a-b)^2)) := by
            field_simp
            ring
      _ = _ := by rw [eq])
  obtain ⟨hx,hy,hu,hv,zero⟩ := h
  exact ⟨hx,hy,hu,hv,by nlinarith [sq_nonneg w],by nlinarith [sq_nonneg z]⟩

theorem all_codes {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (codes : ℕ → Finset ℕ) (gap : ℕ → ℕ → X → ℝ) (tol : ℕ → ℝ)
    {K C : ℝ} (hk : 0 < K) (hc : 0 ≤ C)
    (count : ∀ n, ((codes n).card : ℝ) ≤ K^n)
    (small : ∀ n, ∀ i ∈ codes n, μ {x | |gap n i x| < tol n} ≤ ENNReal.ofReal (C/(2*K)^n)) :
    ∀ᵐ x ∂μ, ∃ N, ∀ n ≥ N, ∀ i ∈ codes n, tol n ≤ |gap n i x| := by
  filter_upwards [ThreeBody.MassSplit.simultaneous μ codes
    (fun n i => {x | |gap n i x| < tol n}) hk hc count small] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  exact ⟨N,fun n hn i hi => le_of_not_gt (hN n hn i hi)⟩

end Review.MassSplit
