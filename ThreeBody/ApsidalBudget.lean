module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The frozen quadrupole integral and finite return budget of R17.
The passage to the frozen integral and the analytic action estimate
are paper arguments. No assumption on independence of kicks is used. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ApsidalBudget
open Real Finset

/-- After integrating the transverse force by parts, only a constant
and a first harmonic multiply the quadrupole. Here `c = cos f`. -/
theorem transverse (e c : ℝ) :
    3*c*(1+e*c)^2 - c*((1+e*c)^2 + (1+e*c)) +
      e*(1-c^2)*(3+2*e*c) = 3*e + (1+2*e^2)*c := by ring

def density (d a b t : ℝ) :=
  d + a*(cos t ^ 2 - sin t ^ 2) + 2*b*sin t*cos t

private def primitive (d a b e t : ℝ) :=
  3*e*(d*t + a*(sin t*cos t) + b*sin t^2) +
    (1+2*e^2)*(d*sin t + a*(sin t - 2/3*sin t^3) - 2/3*b*cos t^3)

private theorem primitive_deriv (d a b e t : ℝ) :
    HasDerivAt (primitive d a b e)
      (density d a b t * (3*e + (1+2*e^2)*cos t)) t := by
  have s := hasDerivAt_sin t
  have c := hasDerivAt_cos t
  have u := (((hasDerivAt_id' t).const_mul d).fun_add
    ((s.fun_mul c).const_mul a)).fun_add ((s.fun_pow 2).const_mul b)
  have v := ((s.const_mul d).fun_add
    ((s.fun_sub ((s.fun_pow 3).const_mul (2/3))).const_mul a)).fun_sub
    ((c.fun_pow 3).const_mul (2/3*b))
  apply ((u.const_mul (3*e)).fun_add (v.const_mul (1+2*e^2))).congr_deriv
  unfold density
  push_cast
  linear_combination -a * (1+2*e^2) * cos t * sin_sq_add_cos_sq t

/-- The answer is independent of both anisotropic coefficients. -/
theorem turn (d a b e : ℝ) :
    (∫ t in (0:ℝ)..2*π, density d a b t * (3*e + (1+2*e^2)*cos t)) =
      6*π*e*d := by
  have hc : Continuous (fun t => density d a b t * (3*e + (1+2*e^2)*cos t)) := by
    unfold density
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive_deriv d a b e t) (hc.intervalIntegrable _ _)]
  simp only [primitive, sin_zero, cos_zero, sin_two_pi, cos_two_pi]
  ring

/-- A positive leading coefficient `d` survives a bounded signed error. -/
theorem advance {p k e d δ : ℝ} (he : 0 < e)
    (a b : ℝ)
    (herr : |k*e*p^2*δ -
      (∫ t in (0:ℝ)..2*π, density d a b t * (3*e + (1+2*e^2)*cos t))| ≤
        3*π*e*d) :
    3*π*d ≤ k*p^2*δ := by
  rw [turn] at herr
  apply le_of_mul_le_mul_right _ he
  linarith [(abs_le.mp herr).1]

/-- In a moving arc of width `w` with excluded gap `η`, a step no
larger than `η/2` cannot wrap unless the reference pays at least `η/2`.
`x` is the offset in the arc, `s` the signed movement of its center.
The wrap counts may be arbitrary integers. -/
theorem window {N : ℕ} {w η : ℝ} {x s drift : ℕ → ℝ} (hw : 0 ≤ w)
    (hη : 0 < η) (hcirc : w + η = 2 * π)
    (hx : ∀ j ≤ N, 0 ≤ x j ∧ x j ≤ w)
    (hstep : ∀ j ∈ range N, drift j ≤ η/2)
    (hmod : ∀ j ∈ range N, ∃ z : ℤ,
      drift j = x (j+1) - x j + s j + 2*π*z) :
    ∑ j ∈ range N, drift j ≤ w + (4*π/η) * ∑ j ∈ range N, |s j| := by
  have step (j : ℕ) (hj : j ∈ range N) :
      drift j ≤ x (j+1) - x j + (4*π/η) * |s j| := by
    obtain ⟨z, hz⟩ := hmod j hj
    by_cases h : z ≤ 0
    · have hscale : 1 ≤ 4*π/η := (le_div_iff₀ hη).mpr (by linarith)
      have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*π by positivity)
        (show (z:ℝ) ≤ 0 by exact_mod_cast h)
      linarith [le_abs_self (s j), mul_le_mul_of_nonneg_right hscale (abs_nonneg (s j))]
    · have hwrap : 2*π ≤ 2*π*z :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ z by omega))
      have h₀ := (hx j (mem_range.mp hj).le).2
      have h₁ := (hx (j+1) (mem_range.mp hj)).1
      have hs : η/2 ≤ |s j| := by linarith [hstep j hj, neg_le_abs (s j)]
      have hpay : 2*π ≤ 4*π/η * |s j| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le]
      linarith [hstep j hj]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib, sum_range_sub, ← mul_sum]
  exact add_le_add_left (by linarith [(hx 0 (Nat.zero_le _)).1, (hx N le_rfl).2]) _

/-- Bound the whole two-half-period clock against holding the initial
energy fixed. Only the shear between visited energies is needed. -/
theorem clock {N : ℕ} {E : ℕ → ℝ} {P : ℝ → ℝ} {S : ℝ} (hs : 0 ≤ S)
    (hP : ∀ j ≤ N, |P (E j) - P (E 0)| ≤ S * |E j - E 0|) :
    |∑ j ∈ range N, ((P (E j) + P (E (j+1)))/2 - P (E 0))| ≤
      N * S * ∑ j ∈ range N, |E (j+1) - E j| := by
  let K := ∑ j ∈ range N, |E (j+1) - E j|
  have bound (j : ℕ) (hj : j ≤ N) : |P (E j) - P (E 0)| ≤ S * K := by
    apply (hP j hj).trans
    apply mul_le_mul_of_nonneg_left _ hs
    rw [← sum_range_sub E j]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => abs_nonneg _))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range N, S * K := by
      apply sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      obtain ⟨h₁,h₂⟩ := abs_le.mp (bound j h.le)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (bound (j+1) h)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by simp [K, mul_assoc]

/-- Normalize `u` to absorb constants, so one turn costs at least
`1/u⁴` of the drift allowance and transfers at most `exp(-u³)`.
`B` pays for *all* gains, including the number of returns. -/
theorem readable {N : ℕ} {u D B p gain : ℝ} {drift kick : ℕ → ℝ}
    (hu : 0 < u) (hD : 0 ≤ D) (hg : 0 ≤ gain)
    (hturn : ∀ j ∈ range N, 1 ≤ drift j * u^4)
    (hspan : ∑ j ∈ range N, drift j ≤ D)
    (htransfer : ∀ j ∈ range N, |kick j| ≤ exp (-(u^3)))
    (hgain : gain * N ≤ exp B)
    (hsignal : exp (-p) ≤ gain * ∑ j ∈ range N, |kick j|) :
    u^3 ≤ B+p ∧ (N:ℝ)^3 ≤ D^3 * (B+p)^4 := by
  have hcount : (N:ℝ) ≤ D * u^4 := by
    calc
      (N:ℝ) = ∑ _j ∈ range N, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ range N, drift j * u^4 := sum_le_sum hturn
      _ ≤ D * u^4 := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hspan (by positivity)
  have h : exp (-p) ≤ exp (B + -(u^3)) := by
    rw [exp_add]
    apply hsignal.trans
    calc
      _ ≤ gain * ∑ _j ∈ range N, exp (-(u^3)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum htransfer) hg
      _ = gain * N * exp (-(u^3)) := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hgain (exp_pos _).le
  have hbits : u^3 ≤ B+p := by linarith [exp_le_exp.mp h]
  refine ⟨hbits, ?_⟩
  calc
    (N:ℝ)^3 ≤ (D*u^4)^3 := pow_le_pow_left₀ (by positivity) hcount _
    _ = D^3 * (u^3)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbits _) (by positivity)

end ThreeBody.ApsidalBudget
