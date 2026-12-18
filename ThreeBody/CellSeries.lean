module

public import ThreeBody.CellLie
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! TB-74. Exponentiate a polynomial derivation formally. We only need
the Leibniz rules, not convergence or an analytic solution in advance. -/
@[expose] public section
noncomputable section
namespace ThreeBody.CellLie
open MvPolynomial

variable {ι : Type} (v : ι → MvPolynomial ι ℝ) (x : ι → ℝ)

def term (n : ℕ) (p : MvPolynomial ι ℝ) :=
  (n.factorial : ℝ)⁻¹ • (mkDerivation ℝ v)^[n] p

@[simp] theorem term_zero (p : MvPolynomial ι ℝ) : term v 0 p = p := by simp [term]

theorem term_succ (n : ℕ) (p : MvPolynomial ι ℝ) :
    term v (n+1) p = ((n:ℝ)+1)⁻¹ • mkDerivation ℝ v (term v n p) := by
  unfold term
  rw [Function.iterate_succ_apply', Derivation.map_smul, smul_smul, Nat.factorial_succ]
  simp [mul_comm]

theorem term_next (n : ℕ) (p : MvPolynomial ι ℝ) :
    mkDerivation ℝ v (term v n p) = ((n:ℝ)+1) • term v (n+1) p := by
  rw [term_succ, smul_inv_smul₀ (by positivity)]

def series (p : MvPolynomial ι ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => eval x (term v n p)

@[simp] theorem coeff (n : ℕ) (p : MvPolynomial ι ℝ) :
    PowerSeries.coeff n (series v x p) = eval x (term v n p) :=
  PowerSeries.coeff_mk _ _

theorem diff (p : MvPolynomial ι ℝ) :
    PowerSeries.derivative (series v x p) = series v x (mkDerivation ℝ v p) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff, coeff, term_succ, ← C_mul', map_mul, eval_C]
  have eq : mkDerivation ℝ v (term v n p) = term v n (mkDerivation ℝ v p) := by
    rw [term, term, Derivation.map_smul, ← Function.iterate_succ_apply' (mkDerivation ℝ v),
      Function.iterate_succ_apply]
  rw [eq]
  field_simp

theorem series_C (a : ℝ) : series v x (C a) = PowerSeries.C a := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h : ∀ j, (mkDerivation ℝ v)^[j] 0 = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [term, Function.iterate_succ_apply, h]

theorem series_add (p q : MvPolynomial ι ℝ) :
    series v x (p+q) = series v x p + series v x q := by
  ext n
  have eq : (mkDerivation ℝ v)^[n] (p+q) =
      (mkDerivation ℝ v)^[n] p + (mkDerivation ℝ v)^[n] q := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  simp only [map_add, coeff, term, eq, smul_add]

theorem series_mul (p q : MvPolynomial ι ℝ) :
    series v x (p*q) = series v x p * series v x q := by
  apply PowerSeries.ext
  intro n
  induction n generalizing p q with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ n ih =>
    apply mul_right_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, diff,
      Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, series_add, map_add, map_add, ih, ih, diff, diff]

def transform : MvPolynomial ι ℝ →+* PowerSeries ℝ where
  toFun := series v x
  map_zero' := by simpa using series_C v x 0
  map_one' := by simpa using series_C v x 1
  map_add' := series_add v x
  map_mul' := series_mul v x

end ThreeBody.CellLie
