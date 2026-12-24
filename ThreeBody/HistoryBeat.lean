module

public import ThreeBody.CoOrbital
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. A beat makes many different tones on the same lag grid.
The row may use any of the local fits; no continuity across resets is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.HistoryBeat
open Real Finset

theorem tail (m : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 63/64) :
    x^(4096*m) ≤ ((1/2 : ℝ)^64)^m := by
  have step : x^64 ≤ (1/2 : ℝ) :=
    (pow_le_pow_left₀ lo hi 64).trans (by norm_num)
  rw [show 4096 = 64*64 by decide, pow_mul, pow_mul]
  gcongr

private theorem cancel {M : ℕ} (a : ℝ) (z : ℤ) (nz : z ≠ 0)
    (small : |(z:ℝ)| < M) (period : (M:ℝ)*a/2 = z*π) :
    ∑ k : Fin M, cos (a*k.val) = 0 := by
  have pos : (0:ℝ) < M := (abs_nonneg _).trans_lt small
  have bd : |a/2| < π := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← abs_of_pos pos, ← abs_mul, ← mul_div_assoc, period, abs_mul, abs_of_pos pi_pos,
      abs_of_pos pos]
    exact mul_lt_mul_of_pos_right small pi_pos
  have ne : sin (a/2) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp bd).1 (abs_lt.mp bd).2]
    intro h
    have e : (z:ℝ)*π = 0 := by rw [← period, mul_div_assoc, h, mul_zero]
    exact nz (Int.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_right pi_pos.ne'))
  have h := sin_mul_sum_cos M a 0
  simp only [period, sin_int_mul_pi, zero_mul, add_zero] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (a*k)) M]
  exact (mul_eq_zero.mp h).resolve_left ne

def rate {n : ℕ} (i : Fin n) : ℝ := 2 * π * (n+i.val) / (4*n)

theorem tones {n : ℕ} (i j : Fin n) :
    ∑ k : Fin (4*n), cos (rate i*k.val) * cos (rate j*k.val) =
      if i = j then ((4*n:ℕ):ℝ)/2 else 0 := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have zi : (0:ℝ) ≤ i.val := by positivity
  have zj : (0:ℝ) ≤ j.val := by positivity
  have add := cancel (M := 4*n) (rate i + rate j) (2*n+i.val+j.val) (by omega)
    (by rw [abs_lt]; push_cast; constructor <;> linarith)
    (by unfold rate; push_cast; field_simp; ring)
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, two_mul_cos_mul_cos, ← sub_mul, ← add_mul]
  rw [Finset.sum_add_distrib, add, add_zero]
  split
  · subst j; simp; ring
  · rename_i ne
    rw [mul_zero]
    apply cancel _ ((i.val:ℤ)-j.val) (by omega)
    · rw [abs_lt]
      push_cast
      constructor <;> linarith
    · unfold rate; push_cast; field_simp; ring

/-- Concatenate arbitrary local lag spaces. Even the assignment of rows
to the spaces can depend on the accuracy and on the true solution. -/
theorem cover {n h r : ℕ} (pos : 0 < n) (leaf : Fin n → Fin h)
    (u : Fin n → Fin r → ℝ) (v : Fin h → Fin r → Fin (4*n) → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (gap : ((n:ℝ)+1)*δ < 1/2)
    (fit : ∀ i k, |(∑ a, u i a * v (leaf i) a k) - cos (rate i*k.val)| ≤ δ) :
    n ≤ h*r := by
  let e : Fin (h*r) ≃ Fin h × Fin r := finProdFinEquiv.symm
  let U : Matrix (Fin n) (Fin (h*r)) ℝ :=
    Matrix.of fun i a => if (e a).1 = leaf i then u i (e a).2 else 0
  let V : Matrix (Fin (h*r)) (Fin (4*n)) ℝ :=
    Matrix.of fun a k => v (e a).1 (e a).2 k
  let T : Matrix (Fin n) (Fin (4*n)) ℝ := Matrix.of fun i k => cos (rate i*k.val)
  apply CoOrbital.bins T T U V (le_refl 0) hd (by omega) (by simpa using gap)
    (fun _ _ => abs_cos_le_one _) tones (by simp)
  intro i k
  have eq : (U*V) i k = ∑ a, u i a * v (leaf i) a k := by
    rw [Matrix.mul_apply, Fintype.sum_equiv e (fun a => U i a * V a k)
      (fun a => (if a.1 = leaf i then u i a.2 else 0) * v a.1 a.2 k) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (leaf i)]
    · simp
    · intro b _ ne; simp [ne]
    · simp
  rw [eq]
  exact fit i k

/-- Apply the reset accounting to a true variation, not to the central
error. `peak` bounds the energy up to the worst point of each leaf. -/
theorem gain (h : ℕ) (x start peak : ℕ → ℝ) {G : ℝ} (pos : 0 ≤ G)
    (initial : ∀ i < h, start i ≤ G*x i)
    (loss : ∀ i < h, peak i ≤ start i + peak i/2)
    (final : ∀ i < h, x (i+1) ≤ G*peak i) :
    x h ≤ (2*G^2)^h*x 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun i hi => initial i (by omega)) (fun i hi => loss i (by omega))
      (fun i hi => final i (by omega))
    have hi : peak h ≤ 2*(G*x h) := by
      linarith only [initial h (by omega), loss h (by omega)]
    rw [pow_succ', mul_assoc]
    refine (final h (by omega)).trans ((mul_le_mul_of_nonneg_left hi pos).trans ?_)
    rw [show G*(2*(G*x h)) = 2*G^2*x h by ring]
    exact mul_le_mul_of_nonneg_left prev (by positivity)

/-- The R30-M budget for a unit initial vector with squared gain
`exp (2λN)` forces a large trial exponent regardless of fit widths. -/
theorem scale {N b : ℕ} {L : ℝ} (date : 0 < N) (fast : 3 ≤ L)
    (cap : exp (2*L*N) ≤ (2:ℝ)^(b^2)) : 8*N < b^2 := by
  have ht : (0:ℝ) < N := by exact_mod_cast date
  have bound := Real.log_le_log (Real.exp_pos _) cap
  rw [Real.log_exp, Real.log_pow] at bound
  have lt : 8*(N:ℝ) < ((b^2:ℕ):ℝ) := by
    nlinarith only [bound, ht, mul_le_mul_of_nonneg_right fast ht.le,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 7/10 by linarith [log_two_lt_d9])
        (Nat.cast_nonneg (α := ℝ) (b^2))]
  exact_mod_cast lt

end ThreeBody.HistoryBeat
