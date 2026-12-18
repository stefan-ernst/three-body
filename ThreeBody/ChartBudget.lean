module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-68. Quantitative choices for the two analytic disks, ambient
truncation and localization. The bit parameter `t` will be `n+s`. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart

def horizon (d n : ℕ) : ℝ := 2^n * (1/2^d)
def radius (m d n : ℕ) : ℝ := (1/2^m) / horizon d n ^ 3
def tracking (m d n : ℕ) : ℝ := 2^m / horizon d n ^ 18
def clearance (m d n : ℕ) : ℝ := 2^m / horizon d n ^ 4
def middle (n : ℕ) := 3*n+n/2
def smallDisk (m t : ℕ) : ℝ := 1 / 2^(3*t + 2*m)

theorem horizon_pos (d n : ℕ) : 0 < horizon d n := by unfold horizon; positivity

theorem radius_pos (m d n : ℕ) : 0 < radius m d n := by
  have := horizon_pos d n
  unfold radius
  positivity

theorem radius_lower (m d n : ℕ) : 1 / (2:ℝ)^(3*n+m) ≤ radius m d n := by
  have le : horizon d n ≤ 2^n := mul_le_of_le_one_right (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d))
      |>.trans_eq (one_div_one))
  have := horizon_pos d n
  unfold radius
  rw [pow_add, Nat.mul_comm 3, pow_mul]
  calc
    _ = (1/2^m) / ((2:ℝ)^n)^3 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ this.le le _)

theorem disk_room (m d n s : ℕ) :
    0 < smallDisk m (n+s) ∧ smallDisk m (n+s) ≤ 1 ∧
      smallDisk m (n+s) * 2^m ≤ radius m d n := by
  unfold smallDisk
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)), ?_⟩
  apply le_trans _ (radius_lower m d n)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tracking_le {m d n : ℕ} (hd : d ≤ n) : tracking m d n ≤ clearance m d n := by
  have h : 1 ≤ horizon d n := by
    rw [horizon, ← div_eq_mul_one_div, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hd
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (horizon_pos _ _) _)
    (pow_le_pow_right₀ h (by decide))

/-- The original mesh estimate is enough up to `H = 2^floor(B/5)`.
This includes smaller dyadic horizons for the same input. -/
theorem mesh_le {m d n B : ℕ} (h : n ≤ d + B/5) :
    2^m * horizon d n / 2^B ≤ clearance m d n := by
  have h5 : horizon d n ^ 5 ≤ (2:ℝ)^B := by
    rw [horizon, ← div_eq_mul_one_div, div_pow, div_le_iff₀ (by positivity),
      ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [clearance, div_le_div_iff₀ (by positivity) (pow_pos (horizon_pos _ _) _),
    mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- A sufficiently late mesh makes the sum of the ball radius and
the tracking error much smaller than the complex flow radius. -/
theorem start_room {m d n s : ℕ} (hd : d ≤ m) (hn : 20*m+10 ≤ n)
    (hs : (n+1)^2 ≤ s) :
    1/(2:ℝ)^s + clearance m d n ≤ 1/2^middle n := by
  have hb : middle n+1 ≤ s := by
    have : 4*n+1 ≤ s := by nlinarith
    unfold middle
    omega
  have h₁ := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(middle n+1))
    (pow_le_pow_right₀ (by norm_num) hb)
  have h₂ : clearance m d n ≤ 1/(2:ℝ)^(middle n+1) := by
    unfold clearance horizon
    rw [mul_pow, div_pow, one_pow, ← pow_mul, ← pow_mul]
    field_simp
    simp only [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold middle; omega)
  apply (add_le_add h₁ h₂).trans_eq
  rw [pow_succ]
  field_simp
  ring

theorem chart_room {m d n : ℕ} (hn : 20*m+10 ≤ n) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    1/(2:ℝ)^middle n ≤ r/4 ∧ 1/(2:ℝ)^middle n ≤ 1/2 ∧
      2*((1+2^m)*(1/(2:ℝ)^middle n)) ≤ radius m d n := by
  have slack : 1/(2:ℝ)^middle n ≤ 1/2^(m+2) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold middle; omega))
  refine ⟨?_,?_,?_⟩
  · rw [pow_add] at slack
    apply slack.trans
    rw [← div_div, show (2:ℝ)^2 = 4 by norm_num]
    exact div_le_div_of_nonneg_right hr (by norm_num)
  · apply slack.trans
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m+2 by omega)
  · apply le_trans _ (radius_lower m d n)
    have le : 1 + (2:ℝ)^m ≤ 2^(m+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le
      (by positivity : 0 ≤ 1/(2:ℝ)^middle n)) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc, ← pow_succ', ← div_eq_mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold middle; omega)

def order (m t : ℕ) := m + 4*t + 3
def growth (m t : ℕ) := order m t + m + (3*t + 2*m) * order m t
def degree (m t : ℕ) := order (growth m t) t
def height (m c t : ℕ) := growth m t + c * (degree m t + 1)
def weightCost (m c w t : ℕ) := w * (height m c t + 4*t + 2 + 1)

theorem growth_bound (m t : ℕ) :
    (order m t : ℝ) * (2^m / smallDisk m t ^ order m t) ≤ 2^growth m t := by
  have h : (order m t : ℝ) ≤ 2^order m t :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := order m t)).le
  refine (mul_le_mul_of_nonneg_right h (by unfold smallDisk; positivity)).trans_eq ?_
  unfold smallDisk growth
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one, ← pow_mul, ← mul_assoc,
    ← pow_add, ← pow_add]

theorem tail_cost (b t : ℕ) : 2 * (2:ℝ)^b / 2^order b t = 1 / 2^(4*t+2) := by
  unfold order
  rw [pow_add, pow_add, pow_add]
  field_simp

theorem height_ge (m c t : ℕ) : m ≤ height m c t := by
  unfold height growth
  omega

/-- A literal polynomial over the naturals, chosen before any horizon,
launch, duration or requested precision. -/
theorem cost_polynomial (m c w : ℕ) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧
      ∀ t, q.eval t = weightCost m c w t + degree m t + height m c t := by
  let j : Polynomial ℕ := Polynomial.C m + 4*Polynomial.X + 3
  let b := j + Polynomial.C m + (3*Polynomial.X + 2*Polynomial.C m)*j
  let D := b + 4*Polynomial.X + 3
  let A := b + Polynomial.C c * (D + 1)
  refine ⟨Polynomial.C w * (A + 4*Polynomial.X + 2 + 1) + D + A, ?_, fun t => ?_⟩
  · unfold A D b j
    compute_degree!
  simp [A,D,b,j,weightCost,height,degree,growth,order]

end ThreeBody.Chart
