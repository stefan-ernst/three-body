module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-240. Noncancellation of the normalized pair accelerations and
the time paid by relative motion. All masses in the projection estimates
are divided by the square of the instantaneous clock rate. -/
@[expose] public noncomputable section
namespace ThreeBody.RelativeLength
open Set
open scoped RealInnerProductSpace

variable {a b d p q m k D U : ℝ}

/-- Signed projections from the two ends towards the third point sum
to the edge length. On a longest edge both projections are nonnegative. -/
theorem longest (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (ad : a ≤ d) (bd : b ≤ d) (hp : |p| ≤ a) (hq : |q| ≤ b)
    (split : p+q = d) (hk : 0 ≤ k)
    (force : m/d^3 + k/d * (p/a^3 + q/b^3) ≤ U) :
    (m+k)/d^3 ≤ U := by
  have h₁ : p/d^3 ≤ p/a^3 :=
    div_le_div_of_nonneg_left (by linarith [(abs_le.mp hq).2]) (by positivity)
      (pow_le_pow_left₀ ha.le ad _)
  have h₂ : q/d^3 ≤ q/b^3 :=
    div_le_div_of_nonneg_left (by linarith [(abs_le.mp hp).2]) (by positivity)
      (pow_le_pow_left₀ hb.le bd _)
  refine le_trans ?_ force
  rw [show (m+k)/d^3 = m/d^3 + k/d * (p/d^3 + q/d^3) by
    rw [← add_div,split]; field_simp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)) _

private theorem tide (hd : 0 < d) (ha : 0 < a) (ab : a ≤ b)
    (tri : b ≤ a+d) (hp : |p| ≤ a) (split : p+q = d) :
    -(3*d/a^3) ≤ p/a^3 + q/b^3 := by
  have hb := ha.trans_le ab
  have h : b^3 - a^3 ≤ 3*d*b^2 := by
    calc
      _ = (b-a)*(b^2+a*b+a^2) := by ring
      _ ≤ d*(3*b^2) := mul_le_mul (by linarith)
        (by nlinarith [mul_le_mul_of_nonneg_left ab hb.le]) (by positivity) hd.le
      _ = _ := by ring
  have h' : 1/a^3 - 1/b^3 ≤ 3*d/(a^3*b) := by
    field_simp
    nlinarith
  have lo := mul_le_mul_of_nonneg_right (abs_le.mp hp).1
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le ab 3)))
  have hi := mul_le_mul_of_nonneg_left h' ha.le
  have h'' : a*(3*d/(a^3*b)) ≤ 3*d/a^3 := by
    field_simp
    exact ab
  rw [show p/a^3 + q/b^3 = d/b^3 + p*(1/a^3 - 1/b^3) by
    rw [← split]; ring]
  linarith [show 0 ≤ d/b^3 by positivity]

/-- For any pair, `m` is its mass sum and `k` the third mass.
`D` is the longest length, so `global` follows from `longest` with
the same total mass. The third pull need not point inward. -/
theorem pair (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hp : |p| ≤ a) (hq : |q| ≤ b)
    (split : p+q = d) (tri : |a-b| ≤ d) (diam : D ≤ max d (max a b))
    (global : (m+k)/D^3 ≤ U)
    (force : m/d^3 + k/d * (p/a^3 + q/b^3) ≤ U) :
    m/d^3 ≤ 25*U := by
  have hu : 0 ≤ U := le_trans (by positivity) global
  have scale (x : ℝ) (hx : 0 < x) (near : D ≤ 2*x) :
      (m+k)/x^3 ≤ 8*U := by
    have bound := div_le_div_of_nonneg_left (add_nonneg hm hk) (by positivity)
      (pow_le_pow_left₀ hD.le near 3)
    rw [show (m+k)/(2*x)^3 = ((m+k)/x^3)/8 by ring] at bound
    linarith
  by_cases near : D ≤ 2*d
  · linarith [scale d hd near,show 0 ≤ k/d^3 by positivity,add_div m k (d^3)]
  have far : D ≤ 2*min a b := by
    rcases abs_le.mp tri with ⟨l,r⟩
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      rw [max_eq_right h] at diam
      rcases le_max_iff.mp diam with h'|h' <;> linarith
    · rw [min_eq_right h]
      rw [max_eq_left h] at diam
      rcases le_max_iff.mp diam with h'|h' <;> linarith
  have low : -(3*d/(min a b)^3) ≤ p/a^3 + q/b^3 := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      exact tide hd ha h (by linarith [(abs_le.mp tri).1]) hp split
    · rw [min_eq_right h,add_comm]
      exact tide hd hb h (by linarith [(abs_le.mp tri).2]) hq (by linarith)
  have bound := mul_le_mul_of_nonneg_left low (show 0 ≤ k/d by positivity)
  rw [show k/d * -(3*d/(min a b)^3) = -3*(k/(min a b)^3) by field_simp] at bound
  have hmin := lt_min ha hb
  have s := scale _ hmin far
  rw [add_div] at s
  linarith [show 0 ≤ m/(min a b)^3 by positivity]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem charge {c A r B : E} {z K : ℝ} (hk : 0 ≤ K)
    (small : ‖c‖ ≤ 1) (clock : z ∈ Icc (0:ℝ) 1)
    (gravity : 1 - z^2 - ‖c‖^2 ≤ 75*‖A‖)
    (size : ‖A‖ ≤ K) (rate : ‖B‖ ≤ K) (loss : ‖r‖ ≤ K*‖c‖) :
    1 ≤ 2*z + (2+5625*(K+K^2))*‖c‖ +
      5625*(⟪c,B⟫ + ⟪A+r,A⟫) := by
  have key : 1 ≤ 2*z + 2*‖c‖ + 5625*‖A‖^2 := by
    nlinarith [sq_nonneg (1-75*‖A‖),mul_le_mul_of_nonneg_left small (norm_nonneg c),
      mul_le_mul_of_nonneg_left clock.2 clock.1]
  have x := (abs_le.mp ((abs_real_inner_le_norm c B).trans
    (mul_le_mul_of_nonneg_left rate (norm_nonneg c)))).1
  have y := (abs_le.mp ((abs_real_inner_le_norm r A).trans
    (mul_le_mul loss size (norm_nonneg A) (by positivity)))).1
  rw [inner_add_left,real_inner_self_eq_norm_sq]
  linarith

/-- `s` is normalized time, `t` elapsed time in units of the horizon,
and `v` accumulated relative length in the joint Euclidean norm.
The acceleration may rotate; no lower bound on speed is required. -/
theorem duration {S K : ℝ} {c A r B : ℝ → E} {t v z : ℝ → ℝ}
    (hs : 0 ≤ S) (hk : 0 ≤ K) (elapsed : t S - t 0 = 1)
    (dt : ∀ s ∈ Icc 0 S, HasDerivAt t (z s) s)
    (dv : ∀ s ∈ Icc 0 S, HasDerivAt v ‖c s‖ s)
    (dc : ∀ s ∈ Icc 0 S, HasDerivAt c (A s + r s) s)
    (da : ∀ s ∈ Icc 0 S, HasDerivAt A (B s) s)
    (small : ∀ s ∈ Icc 0 S, ‖c s‖ ≤ 1)
    (clock : ∀ s ∈ Icc 0 S, z s ∈ Icc (0:ℝ) 1)
    (gravity : ∀ s ∈ Icc 0 S, 1 - z s^2 - ‖c s‖^2 ≤ 75*‖A s‖)
    (size : ∀ s ∈ Icc 0 S, ‖A s‖ ≤ K)
    (rate : ∀ s ∈ Icc 0 S, ‖B s‖ ≤ K)
    (loss : ∀ s ∈ Icc 0 S, ‖r s‖ ≤ K*‖c s‖) :
    S ≤ 2 + 11250*K + (2+5625*(K+K^2))*(v S - v 0) := by
  let C := 2+5625*(K+K^2)
  let f := fun s => 2*t s + C*v s + 5625*⟪c s,A s⟫ - s
  have df (s : ℝ) (h : s ∈ Icc 0 S) : HasDerivAt f
      (2*z s + C*‖c s‖ + 5625*(⟪c s,B s⟫ + ⟪A s+r s,A s⟫) - 1) s :=
    ((((dt s h).const_mul 2).fun_add ((dv s h).const_mul C)).fun_add
      (((dc s h).inner ℝ (da s h)).const_mul 5625)).fun_sub (hasDerivAt_id' s)
  have mono : MonotoneOn f (Icc 0 S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S)
      (fun s h => (df s h).continuousAt.continuousWithinAt)
      (fun s h => (df s (interior_subset h)).hasDerivWithinAt)
      (fun s h => by
        have u := interior_subset h
        exact sub_nonneg.mpr (charge hk (small s u) (clock s u) (gravity s u)
          (size s u) (rate s u) (loss s u)))
  have ends (s : ℝ) (h : s ∈ Icc 0 S) : |⟪c s,A s⟫| ≤ K :=
    (abs_real_inner_le_norm ..).trans ((mul_le_mul (small s h) (size s h)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h := mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  unfold f C at h
  linarith [(abs_le.mp (ends 0 (left_mem_Icc.mpr hs))).1,
    (abs_le.mp (ends S (right_mem_Icc.mpr hs))).2]

end ThreeBody.RelativeLength
