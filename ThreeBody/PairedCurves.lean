module

public import ThreeBody.SharedCurves
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-146 / R17a. From a filtered line to a two-wire correlation,
and the finite rectangle deficit. The production of the line and the
arithmetic tensor geometry correlation theorem are paper inputs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PairedCurves
open Finset
open scoped ComplexInnerProductSpace

/-- In cycles. The integer `a*l` disappears in the character. -/
theorem split (a b k l d : ℝ) (hd : 0 < d) :
    (d*a+b)*(k+d*l)/d^2 = a*l + a*k/d + b*l/d + b*k/d^2 := by
  field_simp
  ring

/-- The cross term is small on a fixed fraction of the rows. -/
theorem twist {b k d : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (short : 32*b ≤ d) (full : k ≤ d) :
    ‖Complex.exp (Complex.I * (↑(2*Real.pi*(b*k/d^2) : ℝ) : ℂ)) - 1‖ ≤ 1/4 := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : b*k/d^2 ≤ 1/32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul short full hk hd.le]
  nlinarith [mul_le_mul (Real.pi_lt_four.le) h (by positivity) (by norm_num)]

/-- Different labels cannot name the same row when the same projection
sees a strong line for its own row and only leakage for the other. -/
theorem distinct {I G : Type*} (row : I → G) (probe : I → G → ℂ)
    {A : ℝ} (hit : ∀ i, A ≤ ‖probe i (row i)‖)
    (miss : ∀ i j, i ≠ j → ‖probe i (row j)‖ < A) :
    Function.Injective row := by
  intro i j h
  by_contra ne
  exact (miss i j ne).not_ge (h ▸ hit i : A ≤ ‖probe i (row j)‖)

/-- The filtered signal and the proposed fit use the same RMS
normalization. Amplitudes may vary independently at every entry. -/
theorem correlation {I : Type*} [Fintype I] (v f y : EuclideanSpace ℂ I)
    (c : I → ℝ) {A M : ℝ} (ha : 0 < A) (unit : ‖v‖ = 1)
    (amp : ∀ i, A ≤ c i)
    (line : ∀ i, ‖f i - c i • v i‖ ≤ c i / 2 * ‖v i‖)
    (size : ‖f‖ ≤ M) (fit : ‖f-y‖ ≤ A/4) :
    0 < ‖y‖ ∧ A * ‖y‖ ≤ (4*M+A) * ‖⟪v,y⟫‖ := by
  have point (i : I) : A/2 * ‖v i‖^2 ≤ (⟪v i, f i⟫).re := by
    have h := (Complex.re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) (v i) (c i • v i - f i)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev ..).le.trans (line i)) (norm_nonneg _)))
    have hii : (⟪v i, v i⟫).re = ‖v i‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
    rw [inner_sub_right, inner_smul_right_eq_smul, Complex.sub_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hii] at h
    nlinarith [mul_le_mul_of_nonneg_right (amp i) (sq_nonneg ‖v i‖)]
  have lower : A/2 ≤ (⟪v,f⟫).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    have h := sum_le_sum (s := univ) (fun i _ => point i)
    rwa [← mul_sum, ← EuclideanSpace.norm_sq_eq, unit, one_pow, mul_one] at h
  have err := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (f-y))
  rw [inner_sub_right, Complex.sub_re, unit, one_mul] at err
  have hit : A/4 ≤ ‖⟪v,y⟫‖ := by linarith [Complex.re_le_norm ⟪v,y⟫]
  have upper : ‖y‖ ≤ M+A/4 := by linarith [norm_sub_norm_le y f, norm_sub_rev f y]
  have pos := norm_inner_le_norm (𝕜 := ℂ) v y
  rw [unit, one_mul] at pos
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left upper ha.le,
    mul_le_mul_of_nonneg_left hit (show 0 ≤ 4*M+A by linarith [norm_nonneg f])]

/-- Four external wires and one width wire. Moving both internal
sites out from the center costs less than the two diagonals. -/
theorem bank {n c x r : ℝ} (hn : 0 ≤ n) (hc : c ≤ 1) (hx : 0 ≤ x)
    (width : r ≤ (2*c-2*x)*n) :
    4*n*Real.sqrt (1-2*c*x+x^2) + 2*x*r ≤ 4*n - 2*n*x^2 := by
  have length : Real.sqrt (1-2*c*x+x^2) ≤ 1-c*x+x^2/2 := by
    have nonneg : 0 ≤ 1-2*c*x+x^2 := by
      nlinarith [sq_nonneg (1-x), mul_le_mul_of_nonneg_right hc hx]
    nlinarith [Real.sq_sqrt nonneg, sq_nonneg (Real.sqrt (1-2*c*x+x^2) - 1)]
  linarith [mul_le_mul_of_nonneg_left length (show 0 ≤ 4*n by positivity),
    mul_le_mul_of_nonneg_left width hx]

/-- `r,s` are log widths, `n` the log radix. `price` is external:
the rectangle comparison at the stated cosine, with all constant losses
(including truncating one alphabet) charged to `C`. -/
theorem obstruction {I : Type*} [Fintype I] (v f y : EuclideanSpace ℂ I)
    (amp : I → ℝ) {A M : ℝ} (ha : 0 < A) (unit : ‖v‖ = 1)
    (large : ∀ i, A ≤ amp i)
    (line : ∀ i, ‖f i - amp i • v i‖ ≤ amp i / 2 * ‖v i‖)
    (size : ‖f‖ ≤ M) (fit : ‖f-y‖ ≤ A/4)
    {n c t x r s C : ℝ} (hn : 0 ≤ n) (circle : c^2+t^2 = 1) (hx : 0 ≤ x)
    (first : r ≤ (2*c-2*x)*n) (second : s ≤ (2*t-2*x)*n)
    (price : 0 < ‖y‖ → A * ‖y‖ ≤ (4*M+A) * ‖⟪v,y⟫‖ →
      4*n ≤ C + max (4*n*Real.sqrt (1-2*c*x+x^2) + 2*x*r)
                     (4*n*Real.sqrt (1-2*t*x+x^2) + 2*x*s)) :
    2*n*x^2 ≤ C := by
  obtain ⟨pos, hit⟩ := correlation v f y amp ha unit large line size fit
  have h := max_le (bank hn (by nlinarith [sq_nonneg t]) hx first)
    (bank hn (by nlinarith [sq_nonneg c]) hx second)
  linarith [price pos hit]

end ThreeBody.PairedCurves
