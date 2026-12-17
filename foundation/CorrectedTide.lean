module

public import CorrectedTideClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-53: the same instantaneous ellipse and mean equation as TB-51,
with a launch-computable inverse-cubic error budget. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Cubic
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Set
variable {M : Masses} {b : Bounds M} {Q V : Triple3} {f : ℝ → Triple3} {D : Set ℝ}

def budget (b : Bounds M) (Q V : Triple3) (t : ℝ) :=
  4*allowance b Q V + gm M * (27648*scale b Q V*t)

/-- A uniform version for launch families: bound the energy coefficient
by A and the energy root plus its allowance by B, independently of gap. -/
theorem budget_le (h : Launch b Q V) {t A B : ℝ} (ht : 0 ≤ t)
    (ha : strength b * (2 + 3*outerCap b Q V/(2*b.v)) ≤ A)
    (hb : K M Q V + allowance b Q V ≤ B) :
    budget b Q V t ≤ (4*A + gm M * (27648 * max 1 (B*A/64) * t)) / b.gap Q^3 := by
  have hd := h.check.clear
  have hv := b.pace
  have hu : 0 ≤ outerCap b Q V :=
    add_nonneg (norm_nonneg _) (div_pos (mul_pos M.grav M.total_pos) (mul_pos hv hd)).le
  have hc := strength_pos b
  have hk : 0 < K M Q V := h.state.positive
  have he : 0 ≤ allowance b Q V := by unfold allowance; positivity
  have e : allowance b Q V ≤ A / b.gap Q^3 :=
    div_le_div_of_nonneg_right ha (pow_pos hd 3).le
  have s : scale b Q V ≤ max 1 (B*A/64) / b.gap Q^3 := by
    apply max_le (div_le_div_of_nonneg_right (le_max_left ..) (pow_pos hd 3).le)
    have k := mul_le_mul hb e he ((add_pos_of_pos_of_nonneg hk he).le.trans hb)
    apply le_trans (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 64))
    rw [← mul_div_assoc,div_right_comm]
    exact div_le_div_of_nonneg_right (le_max_right ..) (pow_pos hd 3).le
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 27648)) ht) (gm_pos M).le))
  exact le_of_eq (by ring)

/-- The candidate angle need not be an exact root. The residual includes
any error in evaluating the initial mean motion times the physical date. -/
theorem certify (h : Launch b Q V) (H : MaximalFlight M Q V D f) {t : ℝ} (ht : 0 ≤ t)
    (u : ℝ) : |‖pair (f t)‖ - h.value u| ≤
      budget b Q V t + 8*gm M*|h.ellipse.mean u - Launch.target M Q V t| := by
  have c : b.Check (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; exact h.check
  have a := c.extend H H.flight.origin (c.forever H.flight.origin H ht) ht
  have cl := clock h.box a
  have drift := square h.box a
  have k := (h.box.state (a.restrict (left_mem_Icc.mpr ht))).2.1
  rw [H.position,H.velocity.deriv] at cl drift k
  have hp : h.ellipse.p = P M (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; rfl
  have hq : h.ellipse.q = C M (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; rfl
  have phase := cl.read ht h.ellipse hp hq h.lower u
  let r := ‖pair (f t)‖
  let k₀ := K M Q V
  let kₜ := K M (f t) (deriv f t)
  let q := C M (f t) (deriv f t)
  have ng := gm_pos M
  have nk : 0 < k₀ := zero_lt_one.trans_le k
  have id : (r - h.value u)*k₀^2 = (k₀^2-kₜ^2)*r + gm M*(h.ellipse.fall u-q) := by
    unfold Launch.value Ellipse.factor q C eccC k₀ kₜ K r
    unfold k₀ K at nk
    field_simp
    ring
  have rr : |r| ≤ 2 := by rw [abs_of_nonneg (norm_nonneg _)]; exact a.inside.2.le.trans h.box.radius
  have kl : 1 ≤ k₀^2 := one_le_pow₀ k
  apply (le_mul_of_one_le_right (abs_nonneg _) kl).trans
  rw [← abs_of_nonneg (sq_nonneg k₀),← abs_mul,id]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_sub_comm (k₀^2),abs_of_pos ng,abs_sub_comm (h.ellipse.fall u)]
  apply (add_le_add (mul_le_mul drift rr (abs_nonneg _) ((abs_nonneg _).trans drift))
    (mul_le_mul_of_nonneg_left phase ng.le)).trans
  change _ ≤ budget b Q V t + 8*gm M*|h.ellipse.mean u - (rate M Q V*t-h.ellipse.p)|
  unfold budget
  exact le_of_eq (by ring)

theorem error (h : Launch b Q V) (H : MaximalFlight M Q V D f) {t : ℝ} (ht : 0 ≤ t) :
    |‖pair (f t)‖ - h.predict t| ≤ budget b Q V t := by
  simpa only [Launch.predict,h.ellipse.solved,sub_self,abs_zero,mul_zero,add_zero] using
    certify h H ht (h.ellipse.solve (Launch.target M Q V t))

theorem forecast (h : Launch b Q V) : ∃ D f, MaximalFlight M Q V D f ∧ Ici 0 ⊆ D ∧
    ∀ t ≥ 0, |‖pair (f t)‖ - h.predict t| ≤ budget b Q V t := by
  obtain ⟨D,f,H,w⟩ := h.check.exists
  exact ⟨D,f,H,w.domain,fun _ ht => error h H ht⟩

end ThreeBody.Foundation.Survivor.Cubic
