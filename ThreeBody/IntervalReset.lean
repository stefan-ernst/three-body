module

public import ThreeBody.TorusBlocks
public import ThreeBody.DateMetric
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-56 / R14d. Extrapolate a short fraction of an interval, then
refit with the original launch row. No minimum carrier spacing is
used. The interval Nikolskii inequality itself is an external input. -/
@[expose] public section
noncomputable section
namespace ThreeBody.IntervalReset
open Set

/-- `mass` is squared integral divided by the enlarged length. The
tail has relative length at most `δ`. Here `k` counts frequencies
with multiplicity, including the polynomial modulation. -/
theorem extend {S M mass k δ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M)
    (nik : S^2 ≤ 4*k^2*mass) (split : mass ≤ M^2 + δ*S^2)
    (step : 8*k^2*δ ≤ 1) : S ≤ 3*k*M := by
  have bound : S^2 ≤ 8*k^2*M^2 := by
    linarith [mul_le_mul_of_nonneg_left split (show 0 ≤ 4*k^2 by positivity),
      mul_le_mul_of_nonneg_right step (sq_nonneg S)]
  by_contra! big
  have h : (3*k*M)^2 < S^2 := by gcongr
  nlinarith [sq_nonneg (k*M)]

/-- Measured imaginary part after demodulation is enough to update a
coarse frequency. Use a quarter radian, not a branch of the argument. -/
theorem phase {x y : ℝ} (small : |x| ≤ 1/4) (obs : |y - Real.sin x| ≤ 1/32) :
    |x-y| ≤ 1/8 := by
  have rem := Real.sin_bound (small.trans (by norm_num))
  have fifth : |x|^5 ≤ (1/4 : ℝ)^5 := by gcongr
  have cube : |x^3| ≤ (1/4 : ℝ)^3 := by rw [abs_pow]; gcongr
  rw [abs_le] at rem obs cube ⊢
  constructor <;> linarith

theorem retune {ω ν L y : ℝ} (hl : 0 < L) (old : |L*(ω-ν)| ≤ 1/8)
    (obs : |y - Real.sin (2*L*(ω-ν))| ≤ 1/32) :
    |2*L*(ω-(ν+y/(2*L)))| ≤ 1/8 := by
  rw [show 2*L*(ω-(ν+y/(2*L))) = 2*L*(ω-ν)-y by field_simp; ring]
  apply phase _ obs
  rw [mul_assoc, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith

/-- Compare a minimizer of a rounded quadratic to a competitor. The
two evaluation errors are paid separately. -/
theorem ridge {loss penalty cost model best ε : ℝ}
    (atFit : loss + penalty ≤ model + ε) (minimizes : model ≤ best)
    (atTarget : best ≤ cost + ε) (hl : 0 ≤ loss) (hp : 0 ≤ penalty) :
    loss ≤ cost + 2*ε ∧ penalty ≤ cost + 2*ε := by
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearize at the extrapolated seed `z`, but use transport at
the true `x`. The mismatch multiplies the *new* error. -/
theorem rebase (A B : E →L[ℝ] E) (x y z fx fz r : E) :
    fz + B (y-z) + r - fx =
    A (y-x) + (r + (fz + B (x-z) - fx) + (B-A) (y-x)) := by
  simp only [sub_apply, map_sub]
  abel

/-- Pull the rebased error to an arbitrary endpoint by the true
propagator. The bound on the forcing can include a multiple of the
unknown sup error on the whole fitting interval. -/
theorem endpoint {T J d b : ℝ} {u f : ℝ → E} {A K : ℝ → E →L[ℝ] E}
    (ht : 0 ≤ T) (hj : 0 ≤ J) (last : K T = 1)
    (du : ∀ t, HasDerivAt u (A t (u t) + f t) t)
    (dk : ∀ t, HasDerivAt K (-((K t).comp (A t))) t)
    (prop : ∀ t ∈ Icc 0 T, ‖K t‖ ≤ J) (init : ‖u 0‖ ≤ d)
    (forcing : ∀ t ∈ Ico 0 T, ‖f t‖ ≤ b) :
    ‖u T‖ ≤ J*(d+T*b) := by
  apply TorusBlocks.forced (B := fun s => J*(d+s*b)) (B' := fun _ => J*b)
    ht last du dk
  · simpa using ((K 0).le_opNorm (u 0)).trans
      (mul_le_mul (prop 0 (left_mem_Icc.mpr ht)) init (norm_nonneg _) hj)
  · intro t
    simpa using (((hasDerivAt_id' t).mul_const b).const_add d).const_mul J
  · intro t h
    exact ((K t).le_opNorm _).trans
      (mul_le_mul (prop t (Ico_subset_Icc_self h)) (forcing t h) (norm_nonneg _) hj)

theorem reset {err J d T r L s : ℝ} (he : 0 ≤ err)
    (transport : err ≤ J*(d + T*(r + L*s^2 + L*s*err)))
    (small : J*T*L*s ≤ 1/2) :
    err ≤ 2*J*(d + T*(r + L*s^2)) := by
  linarith [mul_le_mul_of_nonneg_right small he]

/-- Normalize flag blocks in the deficit. `a` is the discount;
the dissipative block has a stronger undivided negative rate. -/
theorem deficit {a neutral stable diag cross : ℝ} (ha : 0 < a)
    (diss : diag ≤ -stable) (off : cross ≤ a*neutral/2 + stable/2) :
    neutral/2 + stable/(2*a) ≤ (a*neutral - diag - cross)/a := by
  field_simp
  linarith

/-- An approximate Gram identity with operator residual at most
one half gives a strict lower bound in every direction. -/
theorem gram_lower {p g r n : ℝ} (model : p = n^2 + g + r) (psd : 0 ≤ g)
    (error : |r| ≤ n^2/2) : n^2/2 ≤ p := by
  linarith [(abs_le.mp error).1]

/-- Changing the local generator of a complex line multiplies both
the squared pairings and the absolute symplectic area by `a²+b²`. -/
theorem line_metric {a b x y h : ℝ} (scale : 0 < a^2+b^2) (area : 0 < h) :
    ((a*x-b*y)^2 + (b*x+a*y)^2) / ((a^2+b^2)*h) = (x^2+y^2)/h := by
  rw [div_eq_div_iff (mul_pos scale area).ne' area.ne']
  ring

end ThreeBody.IntervalReset
