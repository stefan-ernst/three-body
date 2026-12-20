module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! TB-199. Uniform Kepler inversion and the two sides of the
absolute-error threshold. The impulse estimates are paper hypotheses. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterOrbit

-- Leading terms in the local frame at radius h². The sense of motion
-- reverses together with the impulse. de is obtained from d(1-e²)
-- at unit semimajor axis and limiting eccentricity one.
theorem impulse {σ h b : ℝ} (sign : σ^2 = 1) :
    let dr := -σ*b/2
    let dt := σ*b/2
    let de := -(σ*h)*(h*dt)
    2*σ*dt = b ∧ -(σ*dt+σ*dr) = 0 ∧ de = -h^2*b/2 ∧
      h^2*(-b)-2*de = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith [congrArg (fun x : ℝ => x*b) sign,
      congrArg (fun x : ℝ => x*b*h^2) sign]

-- The sin term in the differentiated Kepler equation loses one
-- power of h, not two, even when the eccentricity tends to one.
theorem anomaly {e s c h b de dM du : ℝ} (hh : 0 < h) (hb : 0 ≤ b)
    (circle : c^2+s^2 = 1) (minor : h^2/4 ≤ 1-e^2)
    (gap : h^2/8 ≤ 1-e*c)
    (shape : |de| ≤ h^2*b) (phase : |dM| ≤ h^3*b)
    (kepler : (1-e*c)*du = dM+s*de) : |du| ≤ 10*h*b := by
  have pos : 0 < 1-e*c := by nlinarith
  have sine : h*|s| ≤ 2*(1-e*c) := by
    have id : (1-e*c)^2 = (c-e)^2 + (1-e^2)*s^2 := by
      linarith [congrArg (fun x : ℝ => (1-e^2)*x) circle]
    have aux : (h*|s|)^2 ≤ (2*(1-e*c))^2 := by
      rw [mul_pow,sq_abs]
      linarith [sq_nonneg (c-e),mul_le_mul_of_nonneg_right minor (sq_nonneg s)]
    nlinarith
  have k := abs_add_le dM (s*de)
  rw [← kepler,abs_mul,abs_of_pos pos,abs_mul] at k
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_left shape (abs_nonneg s),
    mul_le_mul_of_nonneg_right gap (mul_nonneg hh.le hb),
    mul_le_mul_of_nonneg_right sine (mul_nonneg hh.le hb)]

-- Project before estimating. In units of semimajor axis the coefficient
-- of de in the radius variation is minus the true-anomaly cosine.
theorem radial {e s c de dM du : ℝ}
    (circle : c^2+s^2 = 1) (elliptic : 0 ≤ 1-e^2)
    (kepler : (1-e*c)*du = dM+s*de) :
    |e-c| ≤ 1-e*c ∧
    (1-e*c)*(e*s*du-c*de) = (e-c)*de+e*s*dM := by
  have id : (1-e*c)^2 = (c-e)^2 + (1-e^2)*s^2 := by
    linarith [congrArg (fun x : ℝ => (1-e^2)*x) circle]
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg elliptic (sq_nonneg s)]
  · linarith [congrArg (fun x : ℝ => e*s*x) kepler,
      congrArg (fun x : ℝ => e*de*x) circle]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- w is the unscaled quarter-turn for mutual range, twice a cosine
-- for central range. Only the allowance and slack set its weight.
theorem predict {z w y : E} {ε η k out : ℝ}
    (he : 0 < ε) (slack : 0 < η)
    (amp : 0 ≤ k ∧ k ≤ (1-η)*ε) (radius : ‖w‖ ≤ 2+η/4)
    (model : ‖y-(z+k • w)‖ ≤ η*ε/4)
    (rounding : |out-‖z+((1-η)*ε/2) • w‖| ≤ η*ε/4) :
    |out-‖y‖| ≤ ε := by
  let m := (1-η)*ε/2
  have km : |k-m| ≤ m := by
    unfold m
    exact abs_le.mpr ⟨by linarith [amp.1],by linarith [amp.2]⟩
  have err := dist_triangle y (z+k • w) (z+m • w)
  simp only [dist_eq_norm] at err
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs] at err
  have dist := abs_norm_sub_norm_le y (z+m • w)
  have acc := mul_le_mul km radius (norm_nonneg w) ((abs_nonneg _).trans km)
  have tot : |‖y‖-‖z+m • w‖| ≤ ε-η*ε/4 := by
    unfold m at *
    linarith [mul_pos slack he,mul_nonneg (sq_nonneg η) he.le]
  obtain ⟨l,r⟩ := abs_le.mp tot
  obtain ⟨u,v⟩ := abs_le.mp rounding
  unfold m at l r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- On the outgoing arc the transverse response is almost exactly
-- opposite to the baseline separation. No linearization of the norm.
theorem distinguish (V : Bool) {u w y : E} {A η r B cut z : ℝ}
    (ha : 0 < A) (slack : 0 < η) (far : 2*A ≤ r)
    (unit : ‖u‖ = 1) (direction : ‖w+ (2:ℝ) • u‖ ≤ η/8)
    (model : ‖y-(r • u+(if V then A else 0) • w)‖ ≤ η*A/8)
    (base : |B-r| ≤ η*A/8) (scale : |cut-A| ≤ η*A/8)
    (answer : |z-‖y‖| ≤ (1-η)*A) : z < B-cut ↔ V = true := by
  have hp := mul_pos slack ha
  obtain ⟨bl,bh⟩ := abs_le.mp base
  obtain ⟨cl,ch⟩ := abs_le.mp scale
  obtain ⟨zl,zh⟩ := abs_le.mp answer
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte,zero_smul,add_zero] at model ⊢
  · have h := (abs_norm_sub_norm_le y (r • u)).trans model
    rw [norm_smul,unit,mul_one,Real.norm_of_nonneg (by linarith : 0 ≤ r)] at h
    exact ⟨fun _ => by linarith [(abs_le.mp h).1],False.elim⟩
  · have d := dist_triangle y (r • u + A • w) ((r-2*A) • u)
    simp only [dist_eq_norm] at d
    have id : r • u + A • w - (r-2*A) • u = A • (w+(2:ℝ) • u) := by
      rw [sub_smul,smul_add,smul_smul,mul_comm A]
      abel
    rw [id,norm_smul,Real.norm_of_nonneg ha.le] at d
    have k := norm_sub_norm_le y ((r-2*A) • u)
    rw [norm_smul,unit,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr far)] at k
    exact ⟨fun _ => trivial,fun _ => by
      linarith [mul_le_mul_of_nonneg_left direction ha.le]⟩

end ThreeBody.EncounterOrbit
