module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two algebraic obstructions for an autonomous clock. All rational
functions here have arbitrary coefficients in a characteristic-zero field. -/
@[expose] public section
noncomputable section
namespace ThreeBody.KeplerForms
open Polynomial

variable {F : Type*} [Field F] [CharZero F] {P Q : F[X]}

def wr (P Q : F[X]) := derivative P * Q - P * derivative Q

theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * derivative P).coeff n = P.coeff n * n := by
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem euler_degree (P : F[X]) : (X * derivative P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hn,zero_mul]

/-- No rational derivative can be a nonzero multiple of 1/X. -/
theorem residue (hQ : Q ≠ 0) (co : IsCoprime P Q) {b : F}
    (h : X * wr P Q = C b * Q^2) : b = 0 := by
  have d : Q ∣ X * derivative Q := by
    apply co.symm.dvd_of_dvd_mul_left
    refine ⟨X * derivative P - C b * Q,?_⟩
    unfold wr at h
    linear_combination -h
  obtain ⟨U,u⟩ := d
  have deg : U.natDegree = 0 := by
    by_cases hu : U = 0
    · simp [hu]
    have a := euler_degree Q
    rw [u,natDegree_mul hQ hu] at a
    omega
  rw [eq_C_of_natDegree_eq_zero deg] at u
  have atTop := congrArg (fun p : F[X] => p.coeff Q.natDegree) u
  simp only [euler_coeff,coeff_mul_C,coeff_natDegree] at atTop
  have top := mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hQ) atTop
  have eq : X * derivative P - P * C (U.coeff 0) = Q * C b := by
    apply mul_right_cancel₀ hQ
    unfold wr at h
    linear_combination h + P * u
  have a := congrArg (fun p : F[X] => p.coeff Q.natDegree) eq
  simp only [coeff_sub,euler_coeff,coeff_mul_C,top,sub_self,coeff_natDegree] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (leadingCoeff_ne_zero.mpr hQ)

/-- A rational logarithmic derivative cannot have a nonzero constant
part at infinity. -/
theorem no_log (hp : P ≠ 0) (hq : Q ≠ 0) {a b c : F} (ha : a ≠ 0)
    (h : X^2 * wr P Q = (C a * X^2 + C b * X + C c) * (P*Q)) : False := by
  let d := P.natDegree + Q.natDegree + 1
  have low : (X^2 * wr P Q).natDegree ≤ d := by
    rw [show X^2 * wr P Q = X * ((X * derivative P) * Q - P * (X * derivative Q))
      by unfold wr; ring]
    have s := natDegree_sub_le ((X * derivative P) * Q) (P * (X * derivative Q))
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    unfold d
    have m := natDegree_mul_le (p:=X * derivative P) (q:=Q)
    have n := natDegree_mul_le (p:=P) (q:=X * derivative Q)
    have := euler_degree P
    have := euler_degree Q
    omega
  have deg : (C a * X^2 + C b * X + C c).natDegree = 2 := by
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul ha,natDegree_X_pow]
    · rw [natDegree_C_mul ha,natDegree_X_pow]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      have u := natDegree_mul_le (p:=C b) (q:=X)
      rw [natDegree_C,natDegree_X] at u
      rw [natDegree_C]
      omega
  have ne : C a * X^2 + C b * X + C c ≠ 0 := by
    intro eq
    simp [eq] at deg
  rw [h,natDegree_mul ne (mul_ne_zero hp hq),deg,natDegree_mul hp hq] at low
  unfold d at low
  omega

theorem constant_of_wr (hq : Q ≠ 0) (co : IsCoprime P Q) (h : wr P Q = 0) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have eq := sub_eq_zero.mp h
  have d : Q ∣ derivative Q := co.symm.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left ..)
  have zero : derivative Q = 0 := by
    by_contra n
    exact (natDegree_derivative_lt (derivative_ne_zero.mp n)).not_ge
      (natDegree_le_of_dvd d n)
  rw [zero,mul_zero] at eq
  exact ⟨derivative_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hq),derivative_eq_zero.mp zero⟩

end ThreeBody.KeplerForms
