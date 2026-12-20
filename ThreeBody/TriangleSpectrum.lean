module

public import ThreeBody.KickSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-162 / R17e. Separating radial/vertical multiples from fast labels
near a spatial Lagrange relative equilibrium. -/
@[expose] public noncomputable section
namespace ThreeBody.TriangleSpectrum
open Real

theorem conic (t l : ℝ) (line : (t^2-t+1)*l = (64*t+1)/66) :
    let x := 65/66-t*l
    let y := 1/66+(t-1)*l
    x+y+l = 1 ∧ x*y+x*l+y*l = 65/4356 := by
  dsimp
  exact ⟨by ring, by linear_combination -l * line⟩

/-- A real-linear vertical return defect vanishes on both axes.
The conjugate term would allow quartic action exchange. -/
theorem exchange (d b : ℂ) (realAxis : d+b = 0)
    (imagAxis : d*Complex.I-b*Complex.I = 0) : d = 0 ∧ b = 0 := by
  rw [← sub_mul] at imagAxis
  have h := sub_eq_zero.mp ((mul_eq_zero.mp imagAxis).resolve_right Complex.I_ne_zero)
  subst b
  have := (add_self_eq_zero.mp realAxis)
  exact ⟨this,this⟩

/-- The restricted limit. The constant response is `(X,√3 Y)`, the
cosine and sine responses at frequency two are `(x,√3 y)` and `(√3 u,v)`.
Only the second row of the constant equation is needed. -/
theorem projection (μ d X Y x y u v : ℝ) (hm : 0 < μ) (ht : μ < 1)
    (hd : d = 1-2*μ)
    (dc : -3*d*X-9*Y = 3/2)
    (cx : -19*x-9*d*y-16*v = 3*d/2)
    (cy : -3*d*x-25*y+16*u = 3/2)
    (sx : -19*u-3*d*v+16*y = 0)
    (sy : -9*d*u-25*v-16*x = 0) :
    let b := μ*(1-μ)
    let C := 3/2*(d*X+3*Y) + 3/4*(d*x+3*y) + 9/8
    C = 18*b/(48+27*b) ∧ 0 < C := by
  intro b C
  have hb : 0 < b := mul_pos hm (by linarith)
  have hx : (219-27*d^2)*x = -24*d := by
    linear_combination -25*cx + 9*d*cy + 16*sy
  have hy : (219-27*d^2)*y = (9*d^2-57)/2 := by
    linear_combination 3*d*cx - 19*cy - 16*sx
  suffices C = 18*b/(48+27*b) by exact ⟨this,this.symm ▸ (by positivity : 0 < 18*b/(48+27*b))⟩
  rw [eq_div_iff (by positivity : 48+27*b ≠ 0)]
  have id : b = (1-d^2)/4 := by unfold b; rw [hd]; ring
  unfold C
  rw [id]
  linear_combination -(219-27*d^2)/8 * dc + 3*d/16 * hx + 9/16 * hy

private theorem no_square {n : ℝ} (irr : Irrational (√n))
    (a b : ℤ) (hb : b ≠ 0) (eq : (a:ℝ)^2 = n * (b:ℝ)^2) : False := by
  have h : ((a:ℝ) / b)^2 = n := by
    rw [div_pow,eq,mul_div_cancel_right₀ _ (by positivity)]
  have he : √n = |(a:ℝ) / b| := by rw [← h, Real.sqrt_sq_eq_abs]
  rcases abs_choice ((a:ℝ) / b) with e|e
  · exact irr.ne_rational a b (he.trans e)
  · exact irr.ne_rational (-a) b (by rw [Int.cast_neg, neg_div]; exact he.trans e)

unseal Nat.sqrt.iter in
private theorem norm_ne (a b c : ℤ) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (44*a^2-5*b^2-39*c^2)^2 - 780*b^2*c^2 ≠ 0 := by
  intro eq
  by_cases h : b*c = 0
  · have zero : 44*a^2-5*b^2-39*c^2 = 0 := by
      rw [show 780*b^2*c^2 = 780*(b*c)^2 by ring,h] at eq
      simpa using eq
    rcases mul_eq_zero.mp h with hb|hc
    · have hc : c ≠ 0 := by
        intro hc
        simp [hb,hc] at zero
        simp [zero,hb,hc] at nz
      apply no_square (n := 1716) (by decide) (44*a) c hc
      exact_mod_cast (show (44*a)^2 = 1716*c^2 by rw [hb] at zero; linear_combination 44*zero)
    · have hb : b ≠ 0 := by
        intro hb
        simp [hb,hc] at zero
        simp [zero,hb,hc] at nz
      apply no_square (n := 220) (by decide) (44*a) b hb
      exact_mod_cast (show (44*a)^2 = 220*b^2 by rw [hc] at zero; linear_combination 44*zero)
  apply no_square (n := 780) (by decide) (44*a^2-5*b^2-39*c^2) (b*c) h
  exact_mod_cast (show (44*a^2-5*b^2-39*c^2)^2 = 780*(b*c)^2 by linear_combination eq)

/-- All signed fast labels at once, including a missing shape mode. -/
theorem fast {x y D : ℝ} (hx : 44*x^2 = 5) (hy : 44*y^2 = 39)
    (a b c : ℤ) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (len : |(a:ℝ)|+|(b:ℝ)|+|(c:ℝ)| ≤ D) :
    1 ≤ 1936*D^3*|(a:ℝ)+b*x+c*y| := by
  have bound (s t : ℝ) (es : s^2 = x^2) (et : t^2 = y^2) :
      |(a:ℝ)+b*s+c*t| ≤ D := by
    have hs : |s| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have ht : |t| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (b:ℝ), abs_nonneg (c:ℝ)]
  have hd := (abs_nonneg _).trans (bound x y rfl rfl)
  let N := (44*a^2-5*b^2-39*c^2)^2 - 780*b^2*c^2
  have low : (1:ℝ) ≤ |(N:ℝ)| := by
    have hn : 0 < |N| := abs_pos.mpr (norm_ne a b c nz)
    exact_mod_cast (show (1:ℤ) ≤ |N| by omega)
  have id : (N:ℝ) = 1936*((a:ℝ)+b*(-x)+c*y)*(a+b*x+c*(-y))*
      (a+b*(-x)+c*(-y))*(a+b*x+c*y) := by
    unfold N
    push_cast
    rw [show (780:ℝ) = 4*5*39 by norm_num, ← hx, ← hy]
    ring
  rw [id, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1936)] at low
  refine low.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc]
  gcongr
  · exact bound _ _ (neg_sq _) rfl
  · exact bound _ _ rfl (neg_sq _)
  · exact bound _ _ (neg_sq _) (neg_sq _)

/-- On a complex action domain a fast line moves by at most `D*δ`.
The fourth factor of D pays for the angular derivative. -/
theorem moved {x y D δ : ℝ} (hx : 44*x^2 = 5) (hy : 44*y^2 = 39)
    (a b c : ℤ) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (len : |(a:ℝ)|+|(b:ℝ)|+|(c:ℝ)| ≤ D)
    (z : ℂ) (err : ‖z - ↑((a:ℝ)+b*x+c*y)‖ ≤ D*δ)
    (cut : 3872*D^4*δ ≤ 1) : 1 ≤ 3872*D^3*‖z‖ := by
  have hd := (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).trans len
  rw [norm_sub_rev] at err
  have lift := (norm_sub_norm_le ..).trans err
  rw [Complex.norm_real, Real.norm_eq_abs] at lift
  linarith [fast hx hy a b c nz len, mul_le_mul_of_nonneg_left lift (pow_nonneg hd 3)]

/-- The length of a multiple of the 1:1 relation cancels exactly. -/
theorem slow (m : ℤ) {u v : ℂ} {δ : ℝ} (gap : δ ≤ ‖u-v‖) :
    (2*|(m:ℝ)|)*δ ≤ 2*‖(m:ℂ)*u-m*v‖ := by
  rw [← mul_sub, norm_mul, Complex.norm_intCast, mul_assoc]
  gcongr

/-- Prefix majorants in the marked Hamilton–Jacobi construction.
`h` is squared amplitude; the nonlinear term is quadratic in the
angle gradient and the perturbation starts at squared `h`. -/
theorem hj {C h : ℝ} (hc : 1 ≤ C) (hh : 0 < h) (small : 4*C^4*h ≤ 1)
    (u : ℕ → ℝ) (start : u 0 = 0)
    (step : ∀ j, 0 ≤ u j → u j ≤ 1 →
      0 ≤ u (j+1) ∧ h*u (j+1) ≤ C*(C*h*u j^2 + C*h^2)) (n : ℕ) :
    0 ≤ u n ∧ u n ≤ 2*C^2*h := by
  induction n with
  | zero => rw [start]; exact ⟨le_rfl, by positivity⟩
  | succ n ih =>
    have room : 2*C^2*h ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right (show C^2 ≤ C^4 by
        exact pow_le_pow_right₀ hc (by decide)) hh.le]
    obtain ⟨lo,hi⟩ := step n ih.1 (ih.2.trans room)
    have sq : u n ^ 2 ≤ h := by
      refine (pow_le_pow_left₀ ih.1 ih.2 2).trans ?_
      linarith [mul_le_mul_of_nonneg_right small hh.le]
    refine ⟨lo,le_of_mul_le_mul_left ?_ hh⟩
    linarith [mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ C^2*h)]

end ThreeBody.TriangleSpectrum
