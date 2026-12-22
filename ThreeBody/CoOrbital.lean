module

public import ThreeBody.ShiftWidth
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-210. Finite steps of the eccentric co-orbital obstruction.
The orbital averages, change of variables and freezing estimate are
paper inputs. The rank test needs only the sampled lag values. -/
@[expose] public noncomputable section
namespace ThreeBody.CoOrbital
open Matrix

/-- Sign of the coefficient of `sin²(i) e²` in `B_g C_G - B_G C_g`
at argument of periapsis π/4. The G derivatives hold axial momentum fixed. -/
theorem drift {G e B₁ B₂ C₁ C₂ : ℝ} (pos : 0 < G) (small : G ≤ 1)
    (bg : B₁ = 7 / (4*(1+G)^2)) (bG' : B₂ = 7 / (4*G))
    (cg : C₁ = -49 / (64*G^5))
    (cG' : C₂ = (-(7/8)*(5*(1+e^2/2)+G^2) + 2*(-31/32-25*e^2/64))/G^6) :
    B₁*C₂ - B₂*C₁ < 0 := by
  rw [bg,bG',cg,cG']
  field_simp
  nlinarith [sq_nonneg e, sq_nonneg G, mul_nonneg pos.le (sub_nonneg.mpr small)]

/-- The slow derivative of a quadratic guard contains no fast factor.
`w` denotes the squared norm of all the other odd coordinates. -/
theorem guard {c x y w : ℝ → ℝ} {t a d u v b : ℝ}
    (hc : HasDerivAt c d t)
    (hx : HasDerivAt x (-6*a*y t + u) t)
    (hy : HasDerivAt y (-c t*a*x t + v) t)
    (hw : HasDerivAt w b t) :
    HasDerivAt (fun s => -c s * x s ^ 2 + 6 * y s ^ 2 + w s)
      (-d * x t ^ 2 - 2*c t*x t*u + 12*y t*v + b) t := by
  convert (((HasDerivAt.neg hc).mul (hx.pow 2)).add ((hy.pow 2).const_mul 6)).add hw using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  ring

/-- Project onto the sampled tones on the right of a proposed fit.
No boundedness or orthogonality of the fitting profiles is required. -/
theorem bins {n r m : ℕ} (X T : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin m) ℝ)
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) (hm : 0 < m)
    (gap : ((n:ℝ)+1)*(δ+ε) < 1/2)
    (unit : ∀ i k, |T i k| ≤ 1)
    (orth : ∀ i j, ∑ k, T i k * T j k = if i = j then (m:ℝ)/2 else 0)
    (freeze : ∀ i k, |X i k - T i k| ≤ δ)
    (fit : ∀ i k, |(U*V) i k - X i k| ≤ ε) : n ≤ r := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  apply ShiftWidth.wide U (V*Tᵀ) (A := (m:ℝ)/4)
    (show 0 ≤ (m:ℝ)*(δ+ε) by positivity)
  · linarith [mul_lt_mul_of_pos_left gap mp]
  intro i j
  rw [← Matrix.mul_assoc,Matrix.mul_apply,show 2*((m:ℝ)/4) = m/2 by ring,
    ← orth,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin m, (δ+ε) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.transpose_apply,← sub_mul,abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (unit j k)).trans
      rw [add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add (fit i k) (freeze i k))
    _ = _ := by simp [mul_add]

end ThreeBody.CoOrbital
