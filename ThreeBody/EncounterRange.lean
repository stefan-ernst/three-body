module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-181. Three noisy squared ranges at lookbacks 1, 2 and 3.
The dates, Kepler estimates and bit costs are supplied on paper. -/
@[expose] public section
namespace ThreeBody.EncounterRange

-- In the radial/tangential frame the incoming line is
-- (D + v*s, w*s).  Its squared miss is not normally D².
theorem projected (D v w T R x : ℝ) (h : 0 < v^2+w^2) :
    (D+v*(T-R*x))^2+(w*(T-R*x))^2 =
      (v^2+w^2)*(R*x-(T+D*v/(v^2+w^2)))^2 + D^2*w^2/(v^2+w^2) := by
  field_simp
  ring

theorem squared {z ρ η R : ℝ} (bound : |ρ| ≤ R) (reading : |z-ρ| ≤ η) :
    |z^2-ρ^2| ≤ η*(2*R+η) := by
  have h : |z+ρ| ≤ 2*R+η := by
    obtain ⟨l,u⟩ := abs_le.mp bound
    obtain ⟨l',u'⟩ := abs_le.mp reading
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul reading h (abs_nonneg _) ((abs_nonneg _).trans reading)

-- The true line of relative motion has unknown speed and center.
-- Bound the perturbed quadratic at every possible minimizing point.
private theorem close {a b c A z w e : ℝ}
    (ha : |a-A| ≤ 2*e) (hb : |b+2*A*z| ≤ 8*e)
    (hc : |c-(A*z^2+w)| ≤ 7*e) {x : ℝ} (hx : |x| ≤ 1) :
    |a*x^2 + b*x + c - (A*(x-z)^2 + w)| ≤ 17*e := by
  have H : |(a-A)*x^2| ≤ 2*e := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans ha
  have K : |(b+2*A*z)*x| ≤ 8*e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hb
  obtain ⟨l,h⟩ := abs_le.mp H
  obtain ⟨l',h'⟩ := abs_le.mp K
  obtain ⟨l'',h''⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- w is the squared miss distance minus the comparison threshold.
theorem discriminate {A z w e y₁ y₂ y₃ : ℝ}
    (pos : 0 < e) (big : 100*e ≤ A) (center : |z| ≤ 1/4)
    (margin : 18*e ≤ |w|)
    (h₁ : |y₁-(A*(1-z)^2+w)| ≤ e)
    (h₂ : |y₂-(A*(2-z)^2+w)| ≤ e)
    (h₃ : |y₃-(A*(3-z)^2+w)| ≤ e) :
    let a := (y₁-2*y₂+y₃)/2
    let b := y₂-y₁-3*a
    let c := y₁-a-b
    4*a*c < b^2 ↔ w < 0 := by
  intro a b c
  obtain ⟨l,h⟩ := abs_le.mp h₁
  obtain ⟨l',h'⟩ := abs_le.mp h₂
  obtain ⟨l'',h''⟩ := abs_le.mp h₃
  have ha : |a-A| ≤ 2*e := by unfold a; apply abs_le.mpr; constructor <;> linarith
  have hb : |b+2*A*z| ≤ 8*e := by unfold b a; apply abs_le.mpr; constructor <;> linarith
  have hc : |c-(A*z^2+w)| ≤ 7*e := by unfold c b a; apply abs_le.mpr; constructor <;> linarith
  have a0 : 0 < a := by linarith [(abs_le.mp ha).1]
  have A0 : 0 < A := by linarith
  have vertex : |(-b)/(2*a)| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos (show 0 < 2*a by positivity),div_le_iff₀ (by positivity)]
    have L := mul_le_mul_of_nonneg_left (abs_le.mp center).1 A0.le
    have H := mul_le_mul_of_nonneg_left (abs_le.mp center).2 A0.le
    obtain ⟨u,v⟩ := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ha).1]
  constructor
  · intro d
    by_contra! nonneg
    rw [abs_of_nonneg nonneg] at margin
    have v := (abs_le.mp (close ha hb hc vertex)).1
    have g : 0 < a*((-b)/(2*a))^2 + b*((-b)/(2*a)) + c := by
      linarith [mul_nonneg A0.le (sq_nonneg ((-b)/(2*a)-z))]
    field_simp at g
    linarith
  · intro neg
    rw [abs_of_neg neg] at margin
    have v := (abs_le.mp (close ha hb hc (center.trans (by norm_num)))).2
    have g : a*z^2+b*z+c < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg a0 g,sq_nonneg (2*a*z+b)]

-- Normalize the projected minimum by half the squared gap scale.
theorem separation (V : Bool) {t d u k m r : ℝ}
    (ht : 2/3 ≤ t ∧ t ≤ 3/4) (hd : 0 < d) (small : d ≤ 1/128)
    (hk : 7/2 ≤ k ∧ k ≤ 127/32)
    (response : |u+t-(if V then k*d else 0)| ≤ d/256)
    (projection : |m-u^2| ≤ d/8) (rounding : |r-(t^2-2*d)| ≤ d/8) :
    d ≤ |m-r| ∧ (m-r < 0 ↔ V = true) := by
  obtain ⟨pl,ph⟩ := abs_le.mp projection
  obtain ⟨rl,rh⟩ := abs_le.mp rounding
  obtain ⟨tl,th⟩ := ht
  have kl := mul_le_mul_of_nonneg_right hk.1 hd.le
  have kh := mul_le_mul_of_nonneg_right hk.2 hd.le
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] at response ⊢
  · obtain ⟨l,h⟩ := abs_le.mp response
    have b := mul_le_mul_of_nonneg_left h (show 0 ≤ t-u by linarith)
    have q := mul_le_mul_of_nonneg_right (show t-u ≤ 2 by linarith) hd.le
    have g : d ≤ m-r := by linarith
    exact ⟨g.trans (le_abs_self _),fun _ => by linarith,False.elim⟩
  · obtain ⟨l,h⟩ := abs_le.mp response
    have b := mul_le_mul_of_nonneg_left (show 3*d ≤ u+t by linarith)
      (show 0 ≤ t-u by linarith)
    have q := mul_le_mul_of_nonneg_right (show 5/4 ≤ t-u by linarith) hd.le
    have g : d ≤ -(m-r) := by linarith
    exact ⟨g.trans (neg_le_abs _),fun _ => trivial,fun _ => by linarith⟩

-- After a rational change of length scale the minimum over the
-- prescribed window is near B, with a drop in [7/3,3] fine units.
theorem window (V : Bool) {B D k e : ℝ} (pos : 0 < e)
    (size : 7/3 ≤ k ∧ k ≤ 3)
    (model : |B-D-(if V then k*e else 0)| ≤ e/16) :
    |B-3/2*e-D| ≤ 2*e ∧
      ∀ y : ℝ, |y-D| ≤ e → (7/6*e < B-y ↔ V = true) := by
  have L := mul_le_mul_of_nonneg_right size.1 pos.le
  have H := mul_le_mul_of_nonneg_right size.2 pos.le
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] at model ⊢
  · obtain ⟨l,h⟩ := abs_le.mp model
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun y hy => ?_⟩
    obtain ⟨g,_⟩ := abs_le.mp hy
    exact ⟨fun _ => by linarith,False.elim⟩
  · obtain ⟨l,h⟩ := abs_le.mp model
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun y hy => ?_⟩
    obtain ⟨_,g⟩ := abs_le.mp hy
    exact ⟨fun _ => trivial,fun _ => by linarith⟩

end ThreeBody.EncounterRange
