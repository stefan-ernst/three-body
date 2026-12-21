module

public import ThreeBody.ShiftWidth
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-205. Finite steps of fitting whole histories. These are
implications, not a formalization of the time or precision budgets. -/
@[expose] public noncomputable section
namespace ThreeBody.HistoryFit
open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

-- A failed ridge fit forces determinant growth. X has the stored
-- blocks as columns, in units of the novelty threshold.
theorem insert (X : Matrix ι κ ℝ) (y x : ι → ℝ)
    (solve : (1 + X * Xᵀ) *ᵥ x = y)
    (pos : 0 < (1 + X * Xᵀ).det)
    (miss : ∀ c : κ → ℝ, 1 < (y - X *ᵥ c) ⬝ᵥ (y - X *ᵥ c) + c ⬝ᵥ c) :
    2 * (1 + X * Xᵀ).det < (1 + X * Xᵀ + vecMulVec y y).det := by
  let A := 1 + X * Xᵀ
  let c := Xᵀ *ᵥ x
  have sum : x + X *ᵥ c = y := by
    simpa only [add_mulVec,one_mulVec,←mulVec_mulVec,c] using solve
  have res : y - X *ᵥ c = x := sub_eq_iff_eq_add.mpr sum.symm
  have proj : (X *ᵥ c) ⬝ᵥ x = c ⬝ᵥ c := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  have cost := miss c
  rw [res] at cost
  have gain : 1 < y ⬝ᵥ x := by
    rw [←sum,add_dotProduct,proj]
    exact cost
  have col : A * replicateCol Unit x = replicateCol Unit y := by
    ext i j
    exact congrFun solve i
  have update : A + vecMulVec y y =
      A * (1 + replicateCol Unit x * replicateRow Unit y) := by
    rw [mul_add,mul_one,←Matrix.mul_assoc,col,vecMulVec_eq Unit]
  change 2*A.det < (A + vecMulVec y y).det
  rw [update,det_mul,det_one_add_replicateCol_mul_replicateRow,mul_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith) pos

-- Each y is an additional normalized column. The normal-equation
-- residual and coefficients are not proof oracles for the algorithm.
theorem growth (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (n : ℕ)
    (empty : X 0 = 0)
    (update : ∀ i < n, X (i+1) * (X (i+1))ᵀ =
      X i * (X i)ᵀ + vecMulVec (y i) (y i))
    (miss : ∀ i < n, ∀ c : κ → ℝ, 1 <
      (y i - X i *ᵥ c) ⬝ᵥ (y i - X i *ᵥ c) + c ⬝ᵥ c) :
    2^n ≤ (1 + X n * (X n)ᵀ).det := by
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    have h := ih (fun i hi => update i (by omega)) (fun i hi => miss i (by omega))
    let A := 1 + X n * (X n)ᵀ
    have pos : 0 < A.det := lt_of_lt_of_le (by positivity) h
    have sol : A *ᵥ (A⁻¹ *ᵥ y n) = y n := by
      rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr pos.ne'),one_mulVec]
    rw [update n (by omega),← add_assoc,pow_succ']
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      (insert _ _ _ sol pos (miss n (by omega))).le

-- Transfer a failed call to its more accurate child join. The
-- threshold is for the true trajectory starting at the passed state.
theorem novel {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (X : F → E) {y z : E} {d : ℝ} (hd : 0 < d)
    (miss : ∀ c, ‖c‖ ≤ 1 → d < ‖y-X c‖) (join : ‖y-z‖ ≤ d/2) :
    ∀ c, (d/2)^2 < ‖z-X c‖^2 + (d/2)^2 * ‖c‖^2 := by
  intro c
  by_cases small : ‖c‖ ≤ 1
  · have h := dist_triangle y z (X c)
    simp only [dist_eq_norm] at h
    have far : d/2 < ‖z-X c‖ := by linarith [miss c small]
    nlinarith [mul_nonneg (sq_nonneg (d/2)) (sq_nonneg ‖c‖)]
  · have h : 1 < ‖c‖^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < (d/2)^2 by positivity),
      sq_nonneg ‖z-X c‖]

-- Prefix Gram energies for the old fitted coefficients minus a
-- witness. A bounded change allows extension with no sample oracle.
theorem extend {d before after future : ℝ} (hd : 0 < d)
    (prefixBound : before ≤ d^2)
    (growth : after ≤ 2*before)
    (observed : future^2 ≤ after) : future ≤ 2*d := by
  nlinarith

-- The linearized residual L is affine, centered at the predictor.
-- Its defect on the true orbit is quadratic, not the error left
-- by the previous solve. Thus every refit resets the error.
theorem reset {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (A : G → E) (L : E → F) (u : E) (a b : G) {K d : ℝ}
    (hk : 4 ≤ K) (hd : 0 < d)
    (witness : ‖A a-u‖ ≤ d) (size : ‖a‖ ≤ 1)
    (defect : ‖L u‖ ≤ d)
    (forward : ‖L (A a)-L u‖ ≤ K*‖A a-u‖)
    (inverse : ‖A b-u‖ ≤ K*‖L (A b)-L u‖)
    (fit : ‖L (A b)‖^2 + d^2*‖b‖^2 ≤ ‖L (A a)‖^2 + d^2*‖a‖^2) :
    ‖A b-u‖ ≤ 4*K^2*d ∧ ‖b‖ ≤ 3*K := by
  have kp : 0 < K := by linarith
  have kd : d ≤ K*d := by nlinarith
  have comp : ‖L (A a)‖ ≤ 2*K*d := by
    linarith [norm_le_norm_sub_add (L (A a)) (L u),
      mul_le_mul_of_nonneg_left witness kp.le]
  have rs : ‖L (A b)‖^2 + (d*‖b‖)^2 ≤ (3*K*d)^2 := by
    have h : d*‖a‖ ≤ d := by nlinarith
    rw [mul_pow]
    rw [←mul_pow d ‖a‖] at fit
    nlinarith [norm_nonneg (L (A a)), mul_nonneg hd.le (norm_nonneg a)]
  have budget : 0 < 3*K*d := by positivity
  have out : ‖L (A b)‖ ≤ 3*K*d := by nlinarith [sq_nonneg (d*‖b‖)]
  have coeff : d*‖b‖ ≤ 3*K*d := by nlinarith [sq_nonneg ‖L (A b)‖]
  have diff : ‖L (A b)-L u‖ ≤ 4*K*d := by
    linarith [norm_sub_le (L (A b)) (L u)]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left diff kp.le],
    le_of_mul_le_mul_left (by linarith) hd⟩

-- One large reciprocal-distance value per row, at distinct lags.
theorem peaks {n r : ℕ} (X : Fin n → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    {d e : ℝ} (he : 0 ≤ e) (gap : ((n:ℝ)+1)*(2*e) < d)
    (diag : ∀ i, |X i i-d| ≤ e) (rest : ∀ i j, i ≠ j → |X i j| ≤ e)
    (fit : ∀ i j, |(A*B) i j-X i j| ≤ e) : n ≤ r := by
  apply ShiftWidth.wide A B (A := d/2) (ε := 2*e) (by positivity) (by linarith)
  intro i j
  rw [show 2*(d/2) = d by ring,two_mul]
  apply le_trans (abs_sub_le _ (X i j) _)
  refine add_le_add (fit i j) ?_
  split
  · subst j; exact diag i
  · simpa using rest i j (by assumption)

end ThreeBody.HistoryFit
