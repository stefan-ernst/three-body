module

public import ThreeBody.ClusterWindow
public import ThreeBody.PairedCurves
public import ThreeBody.PinnedTorus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-147 / R17b. Rate recovery without a lower amplitude bound,
and an energy check for independently fitted (possibly close) rates. -/
@[expose] public section
noncomputable section
namespace ThreeBody.MatchedRates
open Set ClusterWindow

/-- The ratio uses only rational operations on rational complex data.
Division by zero yields zero, including in the implementation rule. -/
def rate (u v : ℂ) : ℝ := max (-4) (min 4 (-(u/v).im))

private theorem clip {x : ℝ} (hx : |x| ≤ 4) (a : ℝ) :
    |x - max (-4) (min 4 a)| ≤ |x-a| := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  rcases le_total a (-4) with h|h
  · rw [min_eq_right (by linarith : a ≤ 4), max_eq_left h,
      abs_of_nonneg (by linarith : 0 ≤ x - -4), abs_of_nonneg (by linarith : 0 ≤ x-a)]
    linarith
  rcases le_total a 4 with k|k
  · rw [min_eq_right k, max_eq_right h]
  rw [min_eq_left k, max_eq_right (by norm_num : (-4:ℝ) ≤ 4),
    abs_of_nonpos (by linarith : x-4 ≤ 0), abs_of_nonpos (by linarith : x-a ≤ 0)]
  linarith

theorem ratio (u v : ℂ) {x : ℝ} (hx : |x| ≤ 4) :
    ‖v‖ * |x-rate u v| ≤ ‖u - (1-Complex.I*x)*v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have h := Complex.abs_im_le_norm (u/v - (1-Complex.I*x))
  rw [Complex.sub_im, Complex.sub_im, Complex.one_im, Complex.I_mul_im,
    Complex.ofReal_re, zero_sub, sub_neg_eq_add, add_comm] at h
  have c := clip hx (-(u/v).im)
  rw [sub_neg_eq_add] at c
  refine (mul_le_mul_of_nonneg_left (c.trans h) (norm_nonneg v)).trans_eq ?_
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hv, mul_comm v]

/-- Consecutive local moments have the form `w, w/(1-i*x)`.
The frequency error is multiplied by the *true* local weight. -/
theorem weighted (w u v : ℂ) {x ε : ℝ} (hx : |x| ≤ 4)
    (hu : ‖u-w‖ ≤ ε) (hv : ‖v-w*node x‖ ≤ ε) :
    ‖w‖ * |x-rate u v| ≤ 70*ε := by
  let z : ℂ := 1-Complex.I*x
  have hz : ‖z‖ ≤ 5 := (norm_sub_le ..).trans (by
    rw [norm_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    linarith)
  have id : z * (w * node x) = w := by
    rw [mul_left_comm, show z * node x = 1 from node_eq x, mul_one]
  have err : ‖z*v-w‖ ≤ 5*ε := by
    have h := mul_le_mul hz hv (norm_nonneg _) (by norm_num)
    rwa [← norm_mul, mul_sub, id] at h
  have r : ‖v‖ * |x-rate u v| ≤ 6*ε := (ratio u v hx).trans (by
    change ‖u-z*v‖ ≤ _
    linarith [norm_sub_le_norm_sub_add_norm_sub u w (z*v), norm_sub_rev (z*v) w])
  have diff : |x-rate u v| ≤ 8 := by
    unfold rate
    rw [abs_le] at hx ⊢
    constructor
    · linarith [show max (-4) (min 4 (-(u/v).im)) ≤ (4 : ℝ) from
        max_le (by norm_num) (min_le_left ..)]
    · linarith [le_max_left (-4:ℝ) (min 4 (-(u/v).im))]
  have bound : ‖w‖ ≤ 5 * ‖v‖ + 5*ε := by
    have h := norm_sub_norm_le w (z*v)
    rw [norm_sub_rev, norm_mul] at h
    linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg v)]
  linarith [mul_le_mul_of_nonneg_right bound (abs_nonneg (x-rate u v)),
    mul_le_mul_of_nonneg_left diff ((norm_nonneg _).trans hu)]

/-- A bounded Lipschitz test includes the short partition, undoing
the window power and the phase at the requested date. -/
theorem readout (w u v : ℂ) {x ε M L : ℝ} (hx : |x| ≤ 4)
    (hu : ‖u-w‖ ≤ ε) (hv : ‖v-w*node x‖ ≤ ε)
    (F : ℝ → ℂ) (size : ‖F (rate u v)‖ ≤ M) (hl : 0 ≤ L)
    (lip : ‖F (rate u v) - F x‖ ≤ L * |x-rate u v|) :
    ‖u*F (rate u v) - w*F x‖ ≤ (M+70*L)*ε := by
  rw [show u*F (rate u v) - w*F x =
    (u-w)*F (rate u v) + w*(F (rate u v)-F x) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_mul hu size (norm_nonneg _) ((norm_nonneg _).trans hu),
    mul_le_mul_of_nonneg_left lip (norm_nonneg w),
    mul_le_mul_of_nonneg_left (weighted w u v hx hu hv) hl]

section Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An integrable scalar majorant permits a sum of entry squares
instead of a matrix operator norm inside the integral. -/
def Energy (f : ℝ → E) (H B : ℝ) : Prop :=
  ∃ (v : ℝ → E) (g : ℝ → ℝ) (a : ℝ), Continuous v ∧ Continuous g ∧
    (∀ t, HasDerivAt f (v t) t) ∧ (∀ t, ‖v t‖^2 ≤ g t) ∧ 0 < a ∧
    (∫ t in (0:ℝ)..H, g t) ≤ H*a^2 ∧ ‖f 0‖ + H*a ≤ B

theorem uniform {f : ℝ → E} {H B : ℝ} (h : Energy f H B) :
    ∀ t ∈ Icc 0 H, ‖f t‖ ≤ B := by
  obtain ⟨v,g,a,cv,cg,d,sq,ha,eg,init⟩ := h
  intro t ht
  have hh := ht.1.trans ht.2
  have first : ‖f t - f 0‖ ≤ ∫ s in (0:ℝ)..H, ‖v s‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      (cv.intervalIntegrable 0 t)]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun s => norm_nonneg (v s)) (cv.norm.intervalIntegrable 0 H))
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
    (f := fun s => 2*a*‖v s‖) (g := fun s => g s + a^2)
    ((continuous_const.mul cv.norm : Continuous (fun s => 2*a*‖v s‖)).intervalIntegrable 0 H)
    ((cg.add continuous_const : Continuous (fun s => g s+a^2)).intervalIntegrable 0 H)
    (fun s _ => by nlinarith [sq s, sq_nonneg (‖v s‖-a)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (cg.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h
  have total : (∫ s in (0:ℝ)..H, ‖v s‖) ≤ H*a := by
    apply le_of_mul_le_mul_left _ ha
    linarith
  linarith [norm_sub_norm_le (f t) (f 0)]

/-- An energy test for the frame, its approximate inverse and both
residuals. The nonlinear remainder bound is local to the trial tube. -/
theorem verify {Q P A : ℝ → E →L[ℝ] E} {e d : ℝ → E}
    {H M r δ ε η C : ℝ} (ht : 0 ≤ H) (hr : 0 < r) (hm : 0 ≤ M)
    (he : 0 ≤ ε) (hd : 0 ≤ η) (hc : 0 ≤ C)
    (ce : ContinuousOn e (Icc 0 H)) (dq : Differentiable ℝ Q)
    (de : ∀ t ∈ Ico 0 H, HasDerivAt e (deriv e t) t)
    (init : ‖e 0‖ ≤ δ)
    (ep : Energy P H M) (eq : Energy Q H M)
    (inv : Energy (fun t => 1 - P t * Q t) H (1/2))
    (adj : Energy (fun t => deriv Q t + Q t * A t) H ε) (defect : Energy d H η)
    (rem : ∀ t ∈ Ico 0 H, ‖e t‖ < r → ‖deriv e t - A t (e t) - d t‖ ≤ C*r^2)
    (test : 2*M*(M*δ + H*(ε*r + M*(η+C*r^2))) < r) :
    ∀ t ∈ Icc 0 H, ‖e t‖ < r := by
  apply PinnedTorus.verify (Q := Q) (P := P) (A := A)
    (R := fun t => deriv Q t + Q t * A t) (b := fun t => deriv e t - A t (e t))
    ht hr hm he (by positivity) ce dq.continuous.continuousOn _ _ init _
    (fun t h => uniform adj t (Ico_subset_Icc_self h)) _ test
  · intro t _
    rw [add_sub_cancel_right]
    exact (dq t).hasDerivAt
  · intro t h
    rw [add_sub_cancel]
    exact de t h
  · exact fun t h => ⟨uniform ep t h, uniform eq t h, uniform inv t h⟩
  · intro t h small
    linarith [norm_sub_norm_le (deriv e t - A t (e t)) (d t),
      rem t h small, uniform defect t (Ico_subset_Icc_self h)]

end Energy

section Digits
open Finset

def phase (x : ℝ) := Complex.exp (↑(2*Real.pi*x) * Complex.I)

theorem phase_mul (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- For a rate `(d*a+b)/d²` in cycles per time and signed date `k+d*l`,
factor the two large phases exactly. The two arrays in each product
see only `(a,k)` and `(b,l)` respectively. -/
theorem matched (a l : ℤ) {d b k : ℝ} (hd : 0 < d)
    (hb : b ∈ Icc 0 d) (hk : k ∈ Icc 0 d) {n : ℕ} (hn : 16 ≤ n) :
    ‖phase ((d*a+b)*(k+d*l)/d^2) -
      ∑ j ∈ range n, (phase (a*k/d) * ((2*Real.pi*(k/d) : ℝ) * Complex.I)^j) *
        (phase (b*l/d) * (↑(b/d) : ℂ)^j / j.factorial)‖ ≤
      (8:ℝ)^n / n.factorial * 2 := by
  have one : phase ((a:ℝ)*l) = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I (a*l) using 2
    push_cast
    ring
  rw [PairedCurves.split _ _ _ _ _ hd, phase_mul, phase_mul, phase_mul, one, one_mul]
  let z : ℂ := (↑(2*Real.pi*(b*k/d^2) : ℝ) : ℂ) * Complex.I
  have mul : z = (↑(2*Real.pi*(k/d)) * Complex.I) * ↑(b/d) := by
    unfold z
    push_cast
    ring
  have small : ‖z‖ ≤ 8 := by
    have cross : 0 ≤ b*k/d^2 := div_nonneg (mul_nonneg hb.1 hk.1) (sq_nonneg _)
    have top : b*k/d^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul, sq]
      exact mul_le_mul hb.2 hk.2 hk.1 hd.le
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul Real.pi_lt_four.le top cross (by norm_num)]
  have id (j : ℕ) :
      (phase (a*k/d) * ((2*Real.pi*(k/d) : ℝ) * Complex.I)^j) *
        (phase (b*l/d) * (↑(b/d) : ℂ)^j / j.factorial) =
      phase (a*k/d) * phase (b*l/d) * (z^j / j.factorial) := by
    rw [mul, mul_pow]
    ring
  have unit (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp_rw [id]
  rw [← mul_sum, ← mul_sub, norm_mul, norm_mul, unit, unit, one_mul, one_mul]
  have tail := Complex.exp_bound' (x := z) (n := n) (by
    rw [div_le_iff₀ (by positivity)]
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith)
  exact tail.trans (by gcongr)

end Digits
end ThreeBody.MatchedRates
