module

public import ThreeBody.TidalFrame
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-179. A sliding labelled return controls the two directions not
accounted for by rigid tilts. The charge itself never divides by spin. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalCycle
open scoped RealInnerProductSpace

variable {E P : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

def charge (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] E) (W : E →ₗ[ℝ] P)
    (x : E) : ℝ := -ω x (M x) + 32 * ‖W x‖^2

/-- `M` and `M'` start at different phases. Their intertwining, rather
than commutation with a single fixed matrix, makes this an invariant. -/
theorem slide (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M M' U : E →ₗ[ℝ] E)
    (W W' : E →ₗ[ℝ] P) (symp : ∀ x y, ω (U x) (U y) = ω x y)
    (turn : ∀ x, M' (U x) = U (M x)) (pair : ∀ x, W' (U x) = W x) (x : E) :
    charge ω M' W' (U x) = charge ω M W x := by
  rw [charge, turn, symp, pair, charge]

/-- Complete the square before estimating the two tilt entries.
On the rotation plane `c I + r WF` is the return and `c I − r WF`
is its inverse. In the application `r j = sin β`. -/
theorem split (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] E)
    (F B : P →ₗ[ℝ] E) (W : E →ₗ[ℝ] P) (c r : ℝ)
    (skew : ∀ x y, ω x y = -ω y x)
    (symp : ∀ x y, ω (M x) (M y) = ω x y)
    (rows : ∀ a x, ω (F a) x = ⟪a, W x⟫)
    (dual : ∀ b, W (B b) = b)
    (forward : ∀ a, M (F a) = F (c • a + r • W (F a)))
    (back : ∀ a, M (F (c • a - r • W (F a))) = F a) (a b : P) :
    charge ω M W (F a + B b) =
      -ω (B b) (M (B b)) - r*‖b‖^2 + (32+r)*‖W (F a + B b)‖^2 := by
  have zero : ⟪a, W (F a)⟫ = 0 := by
    rw [← rows]
    linarith [skew (F a) (F a)]
  have pull (x : E) : ω (F a) (M x) = ⟪c • a - r • W (F a), W x⟫ := by
    rw [← rows, ← symp _ x, back]
  have cross : ω (B b) (M (F a)) = -⟪c • a + r • W (F a), b⟫ := by
    rw [skew, forward, rows, dual]
  rw [charge, map_add M, map_add ω, LinearMap.add_apply, map_add, map_add,
    pull, pull, cross, map_add W, dual, norm_add_sq_real]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    zero]
  ring

/-- In the zero-spin limit the return is a shear along the tilt
columns. Its two coefficients may have opposite signs. -/
theorem shear (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] E)
    (F B : P →ₗ[ℝ] E) (D : P →ₗ[ℝ] P)
    (skew : ∀ x y, ω x y = -ω y x)
    (dual : ∀ a b, ω (F a) (B b) = ⟪a,b⟫)
    (turn : ∀ b, M (B b) = B b + F (D b)) (b : P) :
    -ω (B b) (M (B b)) = ⟪D b,b⟫ := by
  rw [turn, map_add, skew _ (F _), dual]
  linarith [skew (B b) (B b)]

/-- The strict slack is needed before passing to nearby returns. -/
theorem margins {x y z : ℝ}
    (hx : x < -0.223) (hy : 0.603 < y) (hz : -0.062 < z) (hz' : z < -0.061) :
    -6 < x⁻¹ ∧ -6 < y⁻¹ ∧ -18 < z⁻¹ ∧ z⁻¹ < -15 := by
  have a := inv_mul_cancel₀ (show x ≠ 0 by linarith)
  have b := inv_pos.mpr (show 0 < y by linarith)
  have d := inv_mul_cancel₀ (show z ≠ 0 by linarith)
  refine ⟨?_, by linarith, ?_, ?_⟩
  · by_contra! h
    linarith [mul_le_mul_of_nonpos_right h (show x ≤ 0 by linarith)]
  · by_contra! h
    linarith [mul_le_mul_of_nonpos_right h (show z ≤ 0 by linarith)]
  · by_contra! h
    linarith [mul_le_mul_of_nonpos_right h (show z ≤ 0 by linarith)]

theorem lower {q s r v w : ℝ} (hs : -6*v ≤ s)
    (eq : q = s - r*v + (32+r)*w) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (lo : -18 ≤ r) (hi : r ≤ -15) : 9*v + 14*w ≤ q := by
  nlinarith only [eq, hs, mul_le_mul_of_nonneg_right lo hw,
    mul_le_mul_of_nonneg_right hi hv]

omit [InnerProductSpace ℝ P] in
/-- The weighted metric works even when the charge vanishes on
the rotation plane. No angular-momentum smallness test involving N. -/
theorem step (a e b : P) (q R N : ℝ) (hr : 0 < R) (hn : 1 ≤ N)
    (floor : ‖b‖^2 ≤ q) (localBound : ‖e‖ ≤ R/(64*N)*‖b‖) :
    ‖a+e‖^2 + R^2*q ≤ (1+1/(8*N)) * (‖a‖^2 + R^2*q) := by
  have np : 0 < N := by linarith
  have hq : 0 ≤ q := (sq_nonneg _).trans floor
  have hb := Real.le_sqrt_of_sq_le floor
  have d : 1/(64*N) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e' : ‖a+e‖ ≤ ‖a‖ + 1/(64*N)*(‖a‖+R*√q) := by
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    refine localBound.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R/(64*N))).trans ?_)
    rw [show R/(64*N)*√q = 1/(64*N)*(R*√q) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have h := TidalFrame.budget (norm_nonneg _) (by positivity) d e'
  rwa [mul_pow, Real.sq_sqrt hq, show 8*(1/(64*N)) = 1/(8*N) by ring] at h

/-- Both signs of the step use the same forward reference period.
The only measured shear in the hypothesis concerns one short step. -/
theorem certified (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M M' U : E →ₗ[ℝ] E)
    (F B : P →ₗ[ℝ] E) (A A' W W' : E →ₗ[ℝ] P) (c r R N : ℝ)
    (hr : 0 < R) (hn : 1 ≤ N) (lo : -18 ≤ r) (hi : r ≤ -15)
    (skew : ∀ x y, ω x y = -ω y x)
    (cycle : ∀ x y, ω (M x) (M y) = ω x y)
    (symp : ∀ x y, ω (U x) (U y) = ω x y)
    (turn : ∀ x, M' (U x) = U (M x)) (pair : ∀ x, W' (U x) = W x)
    (span : ∀ x, ∃ a b, x = F a + B b)
    (read : ∀ a b, A (F a + B b) = a)
    (transport : ∀ a, A' (U (F a)) = a)
    (rows : ∀ a x, ω (F a) x = ⟪a, W x⟫)
    (dual : ∀ b, W (B b) = b)
    (forward : ∀ a, M (F a) = F (c • a + r • W (F a)))
    (back : ∀ a, M (F (c • a - r • W (F a))) = F a)
    (test : ∀ b, -6*‖b‖^2 ≤ -ω (B b) (M (B b)))
    (localBound : ∀ b, ‖A' (U (B b))‖ ≤ R/(64*N)*‖b‖) (x : E) (hx : x ≠ 0) :
    0 < ‖A x‖^2 + R^2*charge ω M W x ∧
    ‖A' (U x)‖^2 + R^2*charge ω M' W' (U x) ≤
      (1+1/(8*N)) * (‖A x‖^2 + R^2*charge ω M W x) := by
  rw [slide ω M M' U W W' symp turn pair]
  obtain ⟨a,b,rfl⟩ := span x
  have eq := split ω M F B W c r skew cycle rows dual forward back a b
  have bound := lower (test b) eq (sq_nonneg _) (sq_nonneg _) lo hi
  have floor : ‖b‖^2 ≤ charge ω M W (F a + B b) := by
    linarith only [bound, sq_nonneg ‖b‖, sq_nonneg ‖W (F a + B b)‖]
  rw [read, map_add U, map_add A', transport]
  refine ⟨?_, step _ _ _ _ _ _ hr hn floor (localBound b)⟩
  have pos : 0 < ‖a‖^2 + R^2*‖b‖^2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hx (by rw [ha, hb, map_zero, map_zero, zero_add])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos (norm_pos_iff.mpr hb)))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact pos.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left floor (sq_nonneg _)))

end ThreeBody.TidalCycle
