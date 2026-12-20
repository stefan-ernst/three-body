import ThreeBody.TriangleSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Review.Triangle
open ThreeBody

theorem mass_line (t l : ℝ) (line : (t^2-t+1)*l = (64*t+1)/66) :
    let x := 65/66-t*l
    let y := 1/66+(t-1)*l
    x+y+l = 1 ∧ x*y+x*l+y*l = 65/4356 :=
  TriangleSpectrum.conic t l line

theorem two_axes (d b : ℂ) (r : d+b = 0) (i : d*Complex.I-b*Complex.I = 0) :
    d = 0 ∧ b = 0 := TriangleSpectrum.exchange d b r i

-- Require the sign and value from the original forced linear equations.
theorem vertical_shift (μ d X Y x y u v : ℝ) (hm : 0 < μ) (ht : μ < 1)
    (hd : d = 1-2*μ)
    (dc : -3*d*X-9*Y = 3/2)
    (cx : -19*x-9*d*y-16*v = 3*d/2)
    (cy : -3*d*x-25*y+16*u = 3/2)
    (sx : -19*u-3*d*v+16*y = 0)
    (sy : -9*d*u-25*v-16*x = 0) :
    let b := μ*(1-μ)
    let C := 3/2*(d*X+3*Y) + 3/4*(d*x+3*y) + 9/8;
    -C/2 = -9*b/(48+27*b) ∧ -C/2 < 0 := by
  obtain ⟨eq,pos⟩ := TriangleSpectrum.projection μ d X Y x y u v hm ht hd dc cx cy sx sy
  intro b C
  unfold C b
  exact ⟨by rw [eq]; ring, by linarith⟩

-- Fast and slow multiplier checks. The original label length L
-- may be larger than the length after combining the radial/vertical pair.
theorem fast_gradient {x y D δ L : ℝ} (hx : 44*x^2 = 5) (hy : 44*y^2 = 39)
    (a b c : ℤ) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (len : |(a:ℝ)|+|(b:ℝ)|+|(c:ℝ)| ≤ L) (cap : L ≤ D)
    (z : ℂ) (err : ‖z - ↑((a:ℝ)+b*x+c*y)‖ ≤ D*δ)
    (cut : 3872*D^4*δ ≤ 1) : L ≤ 3872*D^4*‖z‖ := by
  have h := TriangleSpectrum.moved hx hy a b c nz (len.trans cap) z err cut
  have hd := ((add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)).trans len).trans cap
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem slow_gradient (m : ℤ) {u v : ℂ} {δ : ℝ} (gap : δ ≤ ‖u-v‖) :
    (2*|(m:ℝ)|)*δ ≤ 2*‖(m:ℂ)*u-m*v‖ :=
  TriangleSpectrum.slow m gap

theorem gradient_budget {C h : ℝ} (hc : 1 ≤ C) (hh : 0 < h) (small : 4*C^4*h ≤ 1)
    (u : ℕ → ℝ) (start : u 0 = 0)
    (step : ∀ j, 0 ≤ u j → u j ≤ 1 →
      0 ≤ u (j+1) ∧ h*u (j+1) ≤ C*(C*h*u j^2 + C*h^2)) (n : ℕ) :
    u n ≤ 2*C^2*h :=
  (TriangleSpectrum.hj hc hh small u start step n).2

end Review.Triangle
