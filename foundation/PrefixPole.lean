module

public import ThreeBody.SpatialShrink
public import ThreeBody.SpaceComplexDisk
public import ThreeBody.SpaceMajorField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R6. A single observed time coordinate controls the speed
of the normalized field and hence the error in the raw prefix readout.
The Hankel displacement estimate is an explicit paper hypothesis. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.PrefixPole
open Steps Real

variable {v : Sphere} {M : Masses} {e : ℝ}

lemma tangent (hv : sq v = 1) :
    sq (sphereField M e v) = sq (outerPart M e v) - chi M e v ^ 2 := by
  have he : sphereField M e v = outerPart M e v - chi M e v • v := by
    rw [sphere_split,normalPart,neg_smul,sub_eq_add_neg]
  have hx : sq (outerPart M e v - v) =
      sq (outerPart M e v) + sq v - 2*chi M e v := by
    simp only [outerPart,Steps.sq,sizeSq,R,r₁,r₂,r₃,Prod.fst_sub,Prod.snd_sub,norm_sub_sq_real,
      chi,dot,real_inner_comm (n M e v).1.1 v.1.1.1,
      real_inner_comm (n M e v).1.2.1 v.1.1.2.1,real_inner_comm (n M e v).1.2.2 v.1.1.2.2,
      real_inner_comm (n M e v).2.1 v.1.2.1,real_inner_comm (n M e v).2.2.1 v.1.2.2.1,
      real_inner_comm (n M e v).2.2.2 v.1.2.2.2]
    ring
  rw [he,sq_line,hx,hv]
  ring

private lemma diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a : ℝ} (h : Major 8 a f) (x : E) :
    ‖f x‖ ≤ a * (‖x‖^2)^4 := by
  obtain ⟨A,hA,ha⟩ := h
  rw [← ha,← pow_mul]
  simpa using ContinuousMultilinearMap.le_of_opNorm_le hA (fun _ => x)

lemma outer (hv : sq v = 1) :
    ‖outerPart M e v‖ ≤ 12 * fieldWeight M e * (1-v.2.1^2)^4 := by
  let w : Sphere := (v.1,0,v.2.2)
  have hw : sq w = 1-v.2.1^2 := by
    simp only [Steps.sq,w] at hv ⊢
    linarith
  have he := diagonal (budget_outer M e) w
  have heq : outerPart M e w = outerPart M e v := by
    simp only [outerPart,n,ell,w]
  rw [heq] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) ((sq_lower w).trans_eq hw) 4)
      (by have := fieldWeight_pos M e; positivity))

/-- Euclidean speed times the inflated contour majorant `20`. -/
theorem speed (M : Masses) (e : ℝ) (hv : sq v = 1) :
    20 * √(sq (width M e • sphereField M e v)) ≤ (1-v.2.1^2)^4 / 16 := by
  have hp := fieldWeight_pos M e
  have ht : sq (sphereField M e v) ≤ 8 * (12 * fieldWeight M e * (1-v.2.1^2)^4)^2 :=
    (le_trans (by rw [tangent hv]; exact sub_le_self _ (sq_nonneg _))
      (sq_upper (outerPart M e v))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (outer hv) 2)
          (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (length_nonneg _),sq_smul,width]
  field_simp
  nlinarith only [ht,sq_nonneg (fieldWeight M e * (1-v.2.1^2)^4)]

/-- `x` is the measured time numerator. `a` pays for measurement and
finite cutoff, `D` bounds the displacement of the transform. -/
theorem posterior {X x D a : ℝ} (hX : 0 ≤ X) (h1 : X ≤ 1)
    (hd : D ≤ (1-X^2)^4 / 16) (hx : |x-X| ≤ a+D) :
    let L := 8/7*(1-x+a)
    1-X ≤ L ∧ D ≤ L^4 := by
  have hu : 0 ≤ 1-X^2 := by nlinarith
  have hq : (1-X^2)^4 ≤ 1-X^2 :=
    pow_le_of_le_one hu (by nlinarith) (by decide)
  have hl : 1-X ≤ 8/7*(1-x+a) := by
    nlinarith [(abs_le.mp hx).2,sq_nonneg (1-X)]
  refine ⟨hl,hd.trans ?_⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
  have he : 1-X^2 ≤ 2*(8/7*(1-x+a)) := by nlinarith [sq_nonneg (1-X)]
  exact (pow_le_pow_left₀ hu he 4).trans_eq (by ring)

end ThreeBody.Space.PrefixPole
