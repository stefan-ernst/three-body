module

public import ThreeBody.EndpointConstraint
public import ThreeBody.ReturnSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-110. Mixed probe area in a shrinking tube, and propagation
of the complex normal reserve after control of the derivative products. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointArea
open Set

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compare to a curve of the carrier, not to the launch. The first
increment costs only its square in distance to the carrier. -/
theorem reach {G : Set E} {x v w : E} {z : ℝ → E} {h k C r : ℝ}
    (hc : 0 ≤ C) (hw : ‖w‖ ≤ 1)
    (curve : ∀ s ∈ Icc 0 h, z s ∈ G ∧ ‖x + s • v - z s‖ ≤ C*s^2)
    (room : C*h^2 + k ≤ r) {s t : ℝ} (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 k) :
    ∃ y ∈ G, ‖x + s • v + t • w - y‖ ≤ r := by
  obtain ⟨mem,err⟩ := curve s hs
  refine ⟨z s,mem,?_⟩
  rw [add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add err ?_).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hc)
      ht.2).trans room))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right ht.1 hw

/-- At lengths `r` and `r²`, value noise proportional to `r³`
is divided by area `r³`, not the square of the shorter side. -/
theorem mixed {f p w : ℝ → ℝ → E} {r ε b : ℝ} {a : E} (hr : 0 < r)
    (df : ∀ t ∈ Icc 0 r, ∀ u ∈ Icc 0 (r^2), HasDerivAt (fun s => f s u) (p t u) t)
    (dp : ∀ t ∈ Icc 0 r, ∀ u ∈ Icc 0 (r^2), HasDerivAt (p t) (w t u) u)
    (bend : ∀ t ∈ Icc 0 r, ∀ u ∈ Icc 0 (r^2), ‖w t u - w 0 0‖ ≤ b)
    (samples : ‖a - ((f r (r^2) - f r 0) - (f 0 (r^2) - f 0 0))‖ ≤ r^3*ε) :
    ‖(r^3)⁻¹ • a - w 0 0‖ ≤ ε + b := by
  have rem := EndpointConstraint.rectangle hr (sq_pos_of_pos hr) df dp bend samples
  rw [show r*r^2 = r^3 by ring, show r^3*ε + b*r^2*r = r^3*(ε+b) by ring] at rem
  have eq : (r^3) • ((r^3)⁻¹ • a - w 0 0) = a - (r^3) • w 0 0 := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at rem
  exact le_of_mul_le_mul_left rem (by positivity)

/-- Differentiate the pullback identity along a third chart direction.
If the second column is tangent to the carrier, the unknown normal
pair in the first column is tested by a measured mixed derivative. -/
theorem paired (ω : E →L[ℝ] E →L[ℝ] ℝ) {x y X Y : ℝ → E} {a b A B : E}
    (dx : HasDerivAt x a 0) (dy : HasDerivAt y b 0)
    (dX : HasDerivAt X A 0) (dY : HasDerivAt Y B 0)
    (pull : ∀ᶠ t in nhds (0:ℝ), ω (X t) (Y t) = ω (x t) (y t)) :
    ω A (Y 0) = ω a (y 0) + ω (x 0) b - ω (X 0) B := by
  have left := (ω.hasFDerivAt.comp_hasDerivAt 0 dX).clm_apply dY
  have right := (ω.hasFDerivAt.comp_hasDerivAt 0 dx).clm_apply dy
  exact eq_sub_of_add_eq (left.unique (right.congr_of_eventuallyEq pull))
end Real

section Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Normal displacement about a complex carrier itinerary. Only a
quadratic one-step remainder and forward subproducts are used. -/
theorem tube {N : ℕ} (u : ℕ → E) (L : ℕ → ℕ → E →L[ℂ] E)
    {M d C : ℝ} (hm : 1 ≤ M) (hd : 0 < d) (hc : 0 ≤ C)
    (diag : ∀ k ≤ N, L k k = 1)
    (comp : ∀ k ≤ N, ∀ i < k, L i k = (L (i+1) k).comp (L i (i+1)))
    (bound : ∀ k ≤ N, ∀ i ≤ k, ‖L i k‖ ≤ M) (init : ‖u 0‖ ≤ d)
    (step : ∀ i < N, ‖u i‖ < 2*M*d → ‖L i (i+1) (u i) - u (i+1)‖ ≤ C*‖u i‖^2)
    (small : 4*N*C*M^2*d < 1) :
    ∀ k ≤ N, ‖u k‖ < 2*M*d := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hm
  refine ReturnSource.pieces u L hp.le (show 0 ≤ C*(2*M*d)^2 by positivity)
    diag comp bound init ?_ ?_
  · intro i hi h
    exact (step i hi h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.le 2) hc)
  · linarith [mul_lt_mul_of_pos_right small (show 0 < M*d by positivity)]
end Complex

end ThreeBody.EndpointArea
