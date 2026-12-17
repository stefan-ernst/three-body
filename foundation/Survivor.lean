module

public import TidalBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Single-date prediction of the inner separation of a spatial triple
from its initial data. All quantities in the error bar are launch data,
the requested time, or the residual of a scalar Kepler equation. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Real Set
variable {M : Masses} {b : Bounds M} {Q V : Triple3} {f : ℝ → Triple3} {D : Set ℝ}

structure Launch (b : Bounds M) (Q V : Triple3) : Prop where
  box : Box b
  check : b.Check Q V
  gap : 1 ≤ b.gap Q
  eccentricity : P M Q V ^ 2 + C M Q V ^ 2 ≤ 9/16

namespace Launch
variable (h : Launch b Q V)

include h in
theorem state : BoundState (gm M) (pair Q) (pair V) := by
  have v := h.check.binding
  unfold specific at v
  refine ⟨gm_pos M,b.lower.trans h.check.inside.1,?_⟩
  rw [mul_div_assoc]
  linarith [b.cost_nonneg b.work_pos.le Q,div_pos (gm_pos M) b.length]

def ellipse : Ellipse where
  first := axisU (gm M) (pair Q) (pair V)
  second := axisV (gm M) (pair Q) (pair V)
  p := P M Q V
  q := C M Q V
  frame := h.state.frame
  regular := h.eccentricity.trans_lt (by norm_num)

theorem lower : 1/4 ≤ h.ellipse.lower := by
  have a : h.ellipse.ecc ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,h.eccentricity.trans (by norm_num)⟩
  unfold Ellipse.lower
  linarith

def value (u : ℝ) := gm M / K M Q V ^ 2 * h.ellipse.factor u
def target (M : Masses) (Q V : Triple3) (t : ℝ) := rate M Q V*t - P M Q V
def predict (t : ℝ) := h.value (h.ellipse.solve (target M Q V t))
def budget (b : Bounds M) (Q : Triple3) (t : ℝ) := (8+55296*t)*δ b Q

theorem certify (H : MaximalFlight M Q V D f) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    |‖pair (f t)‖ - h.value u| ≤ budget b Q t + 16*|h.ellipse.mean u-target M Q V t| := by
  have c : b.Check (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; exact h.check
  have a := c.extend H H.flight.origin (c.forever H.flight.origin H ht) ht
  have far : 1 ≤ b.gap (f 0) := H.position.symm ▸ h.gap
  have clock := h.box.clock a far
  have drift := h.box.energy a
  have k := (h.box.state (a.restrict (left_mem_Icc.mpr ht))).2.1
  rw [H.position,H.velocity.deriv] at clock drift k
  have hp : h.ellipse.p = P M (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; rfl
  have hq : h.ellipse.q = C M (f 0) (deriv f 0) := by rw [H.position,H.velocity.deriv]; rfl
  have phase := clock.read ht h.ellipse hp hq h.lower u
  let r := ‖pair (f t)‖
  let k₀ := K M Q V
  let kₜ := K M (f t) (deriv f t)
  let q := C M (f t) (deriv f t)
  have ng := gm_pos M
  have nk : 0 < k₀ := zero_lt_one.trans_le k
  have id : (r - h.value u)*k₀^2 = (k₀^2-kₜ^2)*r + gm M*(h.ellipse.fall u-q) := by
    unfold value Ellipse.factor q C eccC k₀ kₜ K r
    unfold k₀ K at nk
    field_simp
    ring
  have rr : |r| ≤ 2 := by rw [abs_of_nonneg (norm_nonneg _)]; exact a.inside.2.le.trans h.box.radius
  have kl : 1 ≤ k₀^2 := one_le_pow₀ k
  apply (le_mul_of_one_le_right (abs_nonneg _) kl).trans
  rw [← abs_of_nonneg (sq_nonneg k₀),← abs_mul,id]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_sub_comm (k₀^2),abs_of_pos ng,abs_sub_comm (h.ellipse.fall u)]
  have d := mul_le_mul drift rr (abs_nonneg _) ((abs_nonneg _).trans drift)
  have e := mul_le_mul h.box.upper phase (abs_nonneg _) (by norm_num)
  change |K M (f t) (deriv f t)^2-K M Q V^2| * |r| +
    gm M * |C M (f t) (deriv f t)-h.ellipse.fall u| ≤ _
  unfold budget target
  change _ ≤ _ + 16*|h.ellipse.mean u-(rate M Q V*t-h.ellipse.p)|
  linarith only [d,e]

theorem error (H : MaximalFlight M Q V D f) {t : ℝ} (ht : 0 ≤ t) :
    |‖pair (f t)‖ - h.predict t| ≤ budget b Q t := by
  simpa only [predict,h.ellipse.solved,sub_self,abs_zero,mul_zero,add_zero] using
    h.certify H ht (h.ellipse.solve (target M Q V t))

theorem forecast : ∃ D f, MaximalFlight M Q V D f ∧ Ici 0 ⊆ D ∧
    ∀ t ≥ 0, |‖pair (f t)‖ - h.predict t| ≤ budget b Q t := by
  obtain ⟨D,f,H,w⟩ := h.check.exists
  exact ⟨D,f,H,w.domain,fun _ ht => h.error H ht⟩

end Launch
end ThreeBody.Foundation.Survivor
