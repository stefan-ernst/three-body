module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R4. From a Cauchy coefficient estimate to a small
binomial basis on each parity of a geometric index cell. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ParityBlock
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound on the coefficients of the normalized derivative
`((1-z²)^r B)^(r) / r!`, at index `m+r`. -/
def Bound (a : ℕ → E) (m : ℕ) : Prop :=
  ∀ r : ℕ, ((m + 2*r).choose r : ℝ) * ‖(fwdDiff 2)^[r] a m‖ ≤ 6 * 32^r

def model (a : ℕ → E) (m d t : ℕ) : E :=
  ∑ r ∈ range d, t.choose r • (fwdDiff 2)^[r] a m

theorem term {a : ℕ → E} {m t : ℕ} (h : Bound a m) (hm : 0 < m)
    (ht : 128*t ≤ m) (r : ℕ) :
    ‖t.choose r • (fwdDiff 2)^[r] a m‖ ≤ 6 * (1/4:ℝ)^r := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht' : 128*(t : ℝ) ≤ m := by exact_mod_cast ht
  have hf : 0 < (r.factorial : ℝ) := by positivity
  have lower : (m : ℝ)^r / r.factorial ≤ ((m + 2*r).choose r : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose r (m + 2*r))
    apply div_le_div_of_nonneg_right _ hf.le
    exact pow_le_pow_left₀ hm'.le (by exact_mod_cast (show m ≤ m + 2*r + 1 - r by omega)) r
  have ratio : (t.choose r : ℝ) ≤ (1/128:ℝ)^r * ((m + 2*r).choose r : ℝ) := by
    refine (Nat.choose_le_pow_div r t).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (1/128:ℝ)^r)))
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) r) hf.le
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right ratio (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h r) (by positivity : 0 ≤ (1/128:ℝ)^r)).trans ?_
  rw [mul_left_comm, ← mul_pow]
  norm_num

omit [NormedSpace ℝ E] in
/-- The finite Newton expansion, with harmless zero padding. -/
theorem exact_model (a : ℕ → E) (m t n : ℕ) (hn : t < n) :
    model a m n t = a (m + 2*t) := by
  unfold model
  rw [show m + 2*t = m + t • (2:ℕ) by simp [mul_comm],
    shift_eq_sum_fwdDiff_iter 2 a t m]
  exact (sum_subset (range_mono hn) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega : t < i), zero_smul]).symm

/-- One degree-`< d` model works simultaneously throughout the half-cell,
including cells with fewer than `d` entries of the given parity. -/
theorem error {a : ℕ → E} {m t : ℕ} (h : Bound a m) (hm : 0 < m)
    (ht : 128*t ≤ m) (d : ℕ) :
    ‖a (m + 2*t) - model a m d t‖ ≤ 8 * (1/4:ℝ)^d := by
  let n := d+t+1
  rw [← exact_model a m t n (by unfold n; omega)]
  unfold model
  rw [← sum_range_add_sum_Ico _ (show d ≤ n by unfold n; omega), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => term h hm ht r).trans ?_)
  calc
    _ = ∑ r ∈ Ico d n, (8 * (1/4:ℝ)^r - 8 * (1/4:ℝ)^(r+1)) := by
      apply sum_congr rfl
      intro r _
      rw [pow_succ]
      ring
    _ = 8 * (1/4:ℝ)^d - 8 * (1/4:ℝ)^n := by
      simpa only [neg_sub_neg] using
        (sum_Ico_sub (fun r => -(8 * (1/4:ℝ)^r)) (show d ≤ n by unfold n; omega))
    _ ≤ _ := sub_le_self _ (by positivity)

open MvPolynomial

/-- Linearization in the current cell, with an exact divisibility remainder.
The multiplier is independent of both the step and the direction. -/
theorem linearize {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) (x : σ → R) :
    ∃ L : (σ → R) →ₗ[R] R, ∀ (t : R) (y : σ → R),
      t^2 ∣ eval (x + t • y) p - eval x p - t * L y := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q ihp ihq =>
    obtain ⟨L, hl⟩ := ihp
    obtain ⟨M, hm⟩ := ihq
    refine ⟨L + M, fun t y => ?_⟩
    obtain ⟨u, hu⟩ := hl t y
    obtain ⟨v, hv⟩ := hm t y
    refine ⟨u+v, ?_⟩
    simp only [map_add, LinearMap.add_apply]
    linear_combination hu + hv
  | mul_X p i ih =>
    obtain ⟨L, hl⟩ := ih
    refine ⟨x i • L + eval x p • LinearMap.proj i, fun t y => ?_⟩
    obtain ⟨u, hu⟩ := hl t y
    refine ⟨u * (x i + t * y i) + L y * y i, ?_⟩
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    linear_combination (x i + t * y i) * hu

open PowerSeries in
/-- The output below index `2*m` is affine in every tail starting at `m`.
The base `x` may include the entire unknown analytic solution. -/
theorem low_coeff {σ R : Type*} [CommRing R]
    (p : MvPolynomial σ R⟦X⟧) (x : σ → R⟦X⟧) (m : ℕ) :
    ∃ L : (σ → R⟦X⟧) →ₗ[R⟦X⟧] R⟦X⟧, ∀ (y : σ → R⟦X⟧) (i : ℕ), i < 2*m →
      PowerSeries.coeff i (eval (x + (PowerSeries.X : R⟦X⟧)^m • y) p) =
        PowerSeries.coeff i (eval x p) + PowerSeries.coeff i (PowerSeries.X^m * L y) := by
  obtain ⟨L, hl⟩ := linearize p x
  refine ⟨L, fun y i hi => ?_⟩
  have h := hl (PowerSeries.X^m) y
  rw [← pow_mul, mul_comm m, PowerSeries.X_pow_dvd_iff] at h
  simpa only [map_sub, sub_eq_zero, sub_eq_iff_eq_add', add_zero] using h i hi

end ThreeBody.ParityBlock
