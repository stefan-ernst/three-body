module

public import ThreeBody.EndpointEllipseCell
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-179. Two forward tests for the vertical tilt of the TB-125 ellipse.
Identifying the incoming and outgoing tides creates an expanding cycle
in the tests, even though each tilt is periodic. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalTilt
open EndpointDiscovery.Phase.Eccentric Real

def height (a x y : ℝ) := (cos a - 3/5)*x + sin a*y
def speed (a x y : ℝ) := (-sin a*x + cos a*y) / r a

/-- The two columns solve the physical-time Jacobi equation. -/
theorem jacobi (x y t : ℝ) :
    HasDerivAt (fun u => height (timeMap.symm u) x y) (speed (timeMap.symm t) x y) t ∧
    HasDerivAt (fun u => speed (timeMap.symm u) x y)
      (-height (timeMap.symm t) x y / r (timeMap.symm t)^3) t := by
  let a := timeMap.symm t
  have hr : 0 < r a := by linarith [lower a]
  have dc := (hasDerivAt_cos a).comp t (time_rate t)
  have ds := (hasDerivAt_sin a).comp t (time_rate t)
  constructor
  · apply ((((dc.sub_const (3/5)).mul_const x).add (ds.mul_const y))).congr_deriv
    unfold speed
    ring
  · apply (((ds.neg.mul_const x).add (dc.mul_const y)).div
      ((dc.const_mul (3/5)).const_sub 1) hr.ne').congr_deriv
    change ((- (cos a * (r a)⁻¹)*x + (-sin a * (r a)⁻¹)*y)*r a -
      (-sin a*x + cos a*y)* (-(3/5*(-sin a*(r a)⁻¹)))) / r a ^ 2 =
      -height a x y / r a ^ 3
    field_simp
    unfold height r
    linear_combination 3*x * sin_sq_add_cos_sq a

/-- The signed radial rate is essential in this local energy. -/
theorem energy (a x y : ℝ) :
    (4/5 * height a x y / r a)^2 +
      (r a * speed a x y - (3/5 * sin a / r a) * height a x y)^2 =
    (4/5*x)^2 + y^2 := by
  have hr : 0 < r a := by linarith [lower a]
  have h : r a * speed a x y - (3/5 * sin a / r a) * height a x y =
      (-(4/5)^2*sin a*x + (cos a - 3/5)*y) / r a := by
    unfold speed height
    field_simp
    unfold r
    linear_combination -15*y * sin_sq_add_cos_sq a
  rw [h]
  field_simp
  unfold height r
  linear_combination 400 * ((4/5*x)^2 + y^2) * sin_sq_add_cos_sq a

private theorem angle :
    0 < cos (timeMap.symm (3/4)) ∧ cos (timeMap.symm (3/4)) < 3/5 ∧
    0 < sin (timeMap.symm (3/4)) := by
  have lo : π/3 < timeMap.symm (3/4) := by
    rw [← timeMap.lt_iff_lt, timeMap.apply_symm_apply]
    change elapsed (π/3) < 3/4
    rw [elapsed, sin_pi_div_three]
    have h : 1 < √(3:ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith [pi_lt_d2]
  have hi : timeMap.symm (3/4) < π/2 := by
    rw [← timeMap.lt_iff_lt, timeMap.apply_symm_apply]
    change 3/4 < elapsed (π/2)
    rw [elapsed, sin_pi_div_two]
    linarith [pi_gt_three]
  have hp := pi_pos
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, hi⟩, ?_, sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith)⟩
  have e := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) lo
  rw [cos_pi_div_three] at e
  linarith

/-- One expanding direction for the *identification*, not the orbit. -/
theorem mismatch :
    let a := timeMap.symm (3/4)
    ∃ x y L : ℝ, 0 < x ∧ 1 < L ∧
      height a x y = height (-a) (-L*x) (-L*y) ∧
      speed a x y = speed (-a) (-L*x) (-L*y) := by
  intro a
  obtain ⟨hc,he,hs⟩ : 0 < cos a ∧ cos a < 3/5 ∧ 0 < sin a := angle
  let u := √(cos a)
  let v := √(3/5 - cos a)
  have hu : 0 < u := Real.sqrt_pos.2 hc
  have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have u2 : u^2 = cos a := Real.sq_sqrt hc.le
  have v2 : v^2 = 3/5 - cos a := Real.sq_sqrt (by linarith)
  have gap : 0 < sin a - u*v := by
    have h : (u*v)^2 < sin a ^ 2 := by
      rw [mul_pow,u2,v2]
      nlinarith [sin_sq_add_cos_sq a]
    nlinarith [mul_pos hu hv]
  let L := (sin a + u*v)/(sin a - u*v)
  have eq : L * (sin a - u*v) = sin a + u*v := div_mul_cancel₀ _ gap.ne'
  refine ⟨u,-v,L,hu, (one_lt_div gap).2 (by linarith [mul_pos hu hv]), ?_, ?_⟩
  · rw [height,height,cos_neg,sin_neg]
    linear_combination (u + L*u)*v2 + v*eq
  · rw [speed,speed,r,r,cos_neg,sin_neg]
    congr 1
    linear_combination (v + L*v)*u2 + u*eq

def reading (G : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :=
  let a := timeMap.symm t
  G ((r a)⁻¹ ^ 3) (height a x y) (speed a x y)

/-- The gain gap is independent of the proposed metric and its conditioning.
Only positivity and degree-two homogeneity at periapsis are needed. -/
theorem obstruction :
    ∃ L : ℝ, 1 < L ∧ ∀ (G : ℝ → ℝ → ℝ → ℝ) (B : ℝ),
      (∀ x y, 0 < x → 0 < reading G 0 x y) →
      (∀ c x y, reading G 0 (c*x) (c*y) = c^2 * reading G 0 x y) →
      0 ≤ B →
      (∀ x y, reading G (3/4) x y ≤ B * reading G 0 x y) →
      (∀ x y, reading G 0 x y ≤ B * reading G (-(3/4)) x y) →
      L ≤ B := by
  obtain ⟨x,y,L,hx,hL,hz,hw⟩ := mismatch
  refine ⟨L,hL,?_⟩
  intro G B pos scale hb out back
  have neg : timeMap.symm (-(3/4)) = -timeMap.symm (3/4) := by
    apply timeMap.injective
    rw [timeMap.apply_symm_apply]
    have e : elapsed (timeMap.symm (3/4)) = 3/4 := timeMap.apply_symm_apply _
    change -(3/4) = elapsed _
    rw [elapsed,sin_neg]
    unfold elapsed at e
    linarith
  have same : reading G (3/4) x y = reading G (-(3/4)) (-L*x) (-L*y) := by
    unfold reading
    dsimp only
    rw [neg,hz,hw,r,r,cos_neg]
  have h := back (-L*x) (-L*y)
  rw [scale, ← same, neg_sq] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (out x y) hb)
  rw [← mul_assoc, ← sq] at h'
  nlinarith [(le_of_mul_le_mul_right h' (pos x y hx))]

/-- Any subdivision into equal short physical steps incurs the same
minimum loss over a leg. The form can be chosen afresh at each depth. -/
theorem short_step :
    ∃ L : ℝ, 1 < L ∧ ∀ (m : ℕ) (G : ℝ → ℝ → ℝ → ℝ) (D : ℝ),
      0 < m → 0 ≤ D →
      (∀ x y, 0 < x → 0 < reading G 0 x y) →
      (∀ c x y, reading G 0 (c*x) (c*y) = c^2 * reading G 0 x y) →
      (∀ t x y, reading G (t + 3/4/m) x y ≤ D * reading G t x y) →
      L ≤ D^m := by
  obtain ⟨L,hl,gap⟩ := obstruction
  refine ⟨L,hl,?_⟩
  intro m G D hm hd pos scale step
  have iter (t x y : ℝ) (j : ℕ) :
      reading G (t + j*(3/4/m)) x y ≤ D^j * reading G t x y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
      exact (step _ x y).trans (mul_le_mul_of_nonneg_left ih hd)
  have leg (t x y : ℝ) : reading G (t + 3/4) x y ≤ D^m * reading G t x y := by
    simpa only [mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)] using iter t x y m
  apply gap G _ pos scale (pow_nonneg hd m)
  · intro x y
    simpa only [zero_add] using leg 0 x y
  · intro x y
    simpa only [neg_add_cancel] using leg (-(3/4)) x y

end ThreeBody.TidalTilt
