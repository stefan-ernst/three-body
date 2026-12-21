module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-179. Simultaneous spin-window division and detection of a
nonzero nonlinear coefficient. The construction of the operator from
the Newtonian return and the zero-exponent implication are on paper. -/
@[expose] public section
namespace ThreeBody.TidalWindow
open Metric Filter
open scoped NNReal Topology

/-- Cross multiplication of the projective equation, with `w` the
section at the translated phase. The unperturbed multiplier is `l²`. -/
theorem disk {l r : ℂ} (unit : l*r = 1) (a b c d v w : ℂ) :
    w - l^2*v - l*(b + a*v - d*w - c*v*w) =
      l*(((r+d)+c*v)*w - ((l+a)*v+b)) := by
  have h := congrArg (fun x => x*w) unit
  change l*r*w = 1*w at h
  linear_combination -h

private theorem weight {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1-z^2‖ = 2*|z.im| := by
  have h : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [show 1-z^2 = -(z*(z-(starRingEnd ℂ) z)) by rw [← h]; ring,
    norm_neg, norm_mul, hz, one_mul, Complex.sub_conj, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

private theorem radial (x : ℝ) (hx : |x| ≤ 1) :
    |x| ≤ 2 * |1-Real.exp (-x)| := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h]
    linarith [Real.add_one_le_exp (-x), neg_le_abs (1-Real.exp (-x))]
  rw [abs_of_nonneg h] at hx ⊢
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h₁ : 2 * (Real.exp x)⁻¹ ≤ 2-x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp x)
      (show 0 ≤ 2-x by linarith)]
  rw [Real.exp_neg]
  linarith [le_abs_self (1-(Real.exp x)⁻¹)]

/-- The boundary solve does not require any interior cancellations. -/
theorem circle {z d e f g : ℂ} (h : ‖z‖ = 1) (hd : ‖d‖ = 1)
    {s B : ℝ} (hs : 0 < s) (small : 2*s ≤ 1) (hb : 0 ≤ B)
    (angle : ‖e‖ = Real.exp (-(2*s*z.im))) (apart : d ≠ e)
    (eq : (d-e)*f = (1-z^2)*g) (bound : ‖g‖ ≤ B) : ‖f‖ ≤ 2*B/s := by
  have hy := Complex.abs_im_le_norm z
  rw [h] at hy
  have ha : |2*s*z.im| = 2*s*|z.im| := by
    rw [abs_mul, abs_of_pos (show 0 < 2*s by positivity)]
  have r := radial (2*s*z.im) (by rw [ha]; nlinarith)
  rw [ha, ← angle, ← hd] at r
  have margin : s*|z.im| ≤ ‖d-e‖ := by linarith [abs_norm_sub_norm_le d e]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr apart)
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖d-e‖ * (‖f‖*s) = 2*|z.im| * ‖g‖*s := by
      rw [← mul_assoc, ← norm_mul, eq, norm_mul, weight h]
    _ ≤ 2*|z.im| * B*s := by gcongr
    _ ≤ ‖d-e‖*(2*B) := by linarith [mul_le_mul_of_nonneg_right margin hb]

/-- Uniform on all Fourier modes, even for divisors arbitrarily
close to zero at either endpoint. `f` is the analytic quotient after
removing any interior pole. Only its boundary equation is needed. -/
theorem division (f E g : ℂ → ℂ) {d : ℂ} (hd : ‖d‖ = 1)
    {s B : ℝ} (hs : 0 < s) (small : 2*s ≤ 1) (hb : 0 ≤ B)
    (hol : DiffContOnCl ℂ f (ball 0 1))
    (angle : ∀ z, ‖z‖ = 1 → ‖E z‖ = Real.exp (-(2*s*z.im)))
    (apart : ∀ z, ‖z‖ = 1 → d ≠ E z)
    (eq : ∀ z, ‖z‖ = 1 → (d-E z)*f z = (1-z^2)*g z)
    (bound : ∀ z, ‖z‖ = 1 → ‖g z‖ ≤ B)
    {w : ℂ} (hw : w ∈ closure (ball (0:ℂ) 1)) :
    ‖f w‖ ≤ 2*B/s := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hol ?_ hw
  intro z hz
  have h : ‖z‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
  exact circle h hd hs small hb (angle z h) (apart z h) (eq z h) (bound z h)

/-- A coefficient is nonzero exactly when a finite iterate clears
its geometric tail. The Lipschitz bound can depend on the label. -/
theorem detect {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {q L : ℝ≥0} (ht : ContractingWith q T)
    {c : X → ℂ} (hc : LipschitzWith L c) (x : X) :
    c (ContractingWith.fixedPoint T ht) ≠ 0 ↔
      ∃ n : ℕ, L * (dist x (T x) * (q:ℝ)^n / (1-q)) < ‖c (T^[n] x)‖ := by
  constructor
  · intro h
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg q)
      (show (q:ℝ) < 1 from sub_pos.mp ht.one_sub_K_pos)
    have tail : Tendsto (fun n : ℕ => (L:ℝ) * (dist x (T x) * (q:ℝ)^n / (1-q)))
        atTop (𝓝 0) := by
      simpa using ((decay.const_mul (dist x (T x))).div_const (1-(q:ℝ))).const_mul (L:ℝ)
    exact (tail.eventually_lt (hc.continuous.tendsto _ |>.comp
      (ht.tendsto_iterate_fixedPoint x) |>.norm) (norm_pos_iff.mpr h)).exists
  · rintro ⟨n,hn⟩ h
    have h₁ := (hc.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (ht.apriori_dist_iterate_fixedPoint_le x n) L.coe_nonneg)
    rw [h, dist_zero_right] at h₁
    exact hn.not_ge h₁

/-- Allow both an inexact operator evaluation and error in extracting
the moment. `scale` converts a moment to length via the jump bound. -/
theorem length {X : Type*} [MetricSpace X] {T : X → X} {q : ℝ≥0}
    (ht : ContractingWith q T) {c : X → ℂ} (hc : LipschitzWith 1 c)
    (x y : X) (hy : T y = y) (v : ℂ) {err res scale total : ℝ}
    (readout : dist v (c x) ≤ err) (step : dist x (T x) ≤ res)
    (pos : 0 ≤ scale) (jump : scale * ‖c y‖ ≤ total) :
    scale * (‖v‖ - err - res / (1-q)) ≤ total := by
  have h := ht.dist_le_of_fixedPoint x hy
  have h₁ : dist (c x) (c y) ≤ res / (1-q) :=
    (hc.dist_le_mul x y).trans (by
      simpa using h.trans (div_le_div_of_nonneg_right step ht.one_sub_K_pos.le))
  have h₂ := (dist_triangle v (c x) (c y)).trans (add_le_add readout h₁)
  have h₃ := dist_triangle v (c y) 0
  rw [dist_zero_right, dist_zero_right] at h₃
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖v‖ - err - res / (1-q) ≤ ‖c y‖)
    pos).trans jump

end ThreeBody.TidalWindow
