module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-183. Direction to range on a short incoming arc.
The bounds on the two Kepler expansions are paper hypotheses. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterBend

-- The shear displaces the two proxy coordinates differently.
theorem contrast (t d c x : ℝ) :
    ((2-x-d+t*c*d) - (-x+c*d)) - (2-d) = (t-1)*c*d := by ring

-- In local radial/transverse coordinates acceleration has derivative
-- diag(2,-1). Propagate a velocity v back by q through cubic order.
def arc (q tide v : ℝ) := -q*v - q^3*tide*v/6

-- No quadratic signal from a perpendicular velocity increment.
theorem cross (q b : ℝ) :
    -2*(arc q 2 2 * arc q 2 (-b/2) + arc q (-1) 2 * arc q (-1) (b/2)) =
      2*b*q^4 + b*q^6/6 := by
  unfold arc
  ring

private theorem product {x y u v q b : ℝ} (hq : 0 < q) (small : q ≤ 1)
    (hb : 0 < b) (tiny : b ≤ q^3)
    (hu : |u| ≤ 3*q) (hv : |v| ≤ b*q)
    (hx : |x-u| ≤ q^3/10000) (hy : |y-v| ≤ b*q^3/10000) :
    |x^2-(x+y)^2 + 2*u*v| ≤ b*q^4/1000 + 4*b*q^5 := by
  have yb : |y| ≤ 2*b*q := by
    have h3 := pow_le_pow_of_le_one hq.le small (show 1 ≤ (3:ℕ) by decide)
    rw [pow_one] at h3
    linarith [mul_pos hb hq,mul_le_mul_of_nonneg_left h3 hb.le,
      show |y| ≤ |y-v|+|v| by simpa using abs_add_le (y-v) v]
  have h1 := mul_le_mul hx yb (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hu hy (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul yb yb (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1 h2 h3
  have a := (abs_le.mp h1)
  have c := (abs_le.mp h2)
  have d := (abs_le.mp h3).2
  have t := mul_le_mul_of_nonneg_left tiny (show 0 ≤ b*q^2 by positivity)
  apply abs_le.mpr
  constructor <;> linarith [a.1,a.2,c.1,c.2,sq_nonneg y]

-- Work with the difference from the launch-only prediction, rather
-- than bounding the Taylor remainders of two separate ranges.
theorem drop (V : Bool) {x y dx dy q b : ℝ}
    (hq : 0 < q) (small : q ≤ 1/10000) (hb : 0 < b) (tiny : b ≤ q^3)
    (hx : |x-arc q 2 2| ≤ q^3/10000) (hy : |y-arc q (-1) 2| ≤ q^3/10000)
    (hdx : |dx-arc q 2 (if V then -b/2 else 0)| ≤ b*q^3/10000)
    (hdy : |dy-arc q (-1) (if V then b/2 else 0)| ≤ b*q^3/10000) :
    |x^2+y^2-((x+dx)^2+(y+dy)^2) - (if V then 2*b*q^4 else 0)| ≤ b*q^4/100 := by
  have sq : q ≤ 1 := by linarith
  have q3 := pow_le_pow_of_le_one hq.le sq (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at q3
  have b3 := mul_le_mul_of_nonneg_left q3 hb.le
  have qp : 0 < q^3 := by positivity
  have bp : 0 < b*q^3 := by positivity
  have X := product hq sq hb tiny (u := arc q 2 2) (by
    unfold arc; apply abs_le.mpr; constructor <;> linarith) (v := arc q 2 (if V then -b/2 else 0))
    (by cases V <;> simp only [arc,Bool.false_eq_true,↓reduceIte] <;>
        apply abs_le.mpr <;> constructor <;> linarith) hx hdx
  have Y := product hq sq hb tiny (u := arc q (-1) 2) (by
    unfold arc; apply abs_le.mpr; constructor <;> linarith) (v := arc q (-1) (if V then b/2 else 0))
    (by cases V <;> simp only [arc,Bool.false_eq_true,↓reduceIte] <;>
        apply abs_le.mpr <;> constructor <;> linarith) hy hdy
  obtain ⟨xl,xh⟩ := abs_le.mp X
  obtain ⟨yl,yh⟩ := abs_le.mp Y
  have q4 := mul_le_mul_of_nonneg_left small (show 0 ≤ b*q^4 by positivity)
  have q5 := mul_le_mul_of_nonneg_left sq (show 0 ≤ b*q^5 by positivity)
  have q6 : 0 < b*q^6 := by positivity
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] at xl xh yl yh ⊢
  · simp only [arc,mul_zero,zero_div,sub_zero] at xl xh yl yh
    apply abs_le.mpr; constructor <;> linarith
  · apply abs_le.mpr; constructor <;> linarith [cross q b]

-- D and R are scaled ranges; a converts them to physical lengths.
theorem readout (V : Bool) {D R a b q e B : ℝ}
    (ha : 0 < a) (he : 0 < e) (hs : 0 < R+D)
    (model : |R^2-D^2-(if V then 2*b*q^4 else 0)| ≤ b*q^4/100)
    (tune : 29/10*e*(R+D) ≤ 2*a*b*q^4 ∧ 2*a*b*q^4 ≤ 31/10*e*(R+D))
    (baseline : |B-a*R| ≤ e/32) :
    |B-3/2*e-a*D| ≤ 2*e ∧
      ∀ z : ℝ, |z-a*D| ≤ e → (3/2*e < B-z ↔ V = true) := by
  have g : |a*R-a*D-(if V then 3*e else 0)| ≤ e/6 := by
    obtain ⟨l,h⟩ := abs_le.mp model
    have lo := mul_le_mul_of_nonneg_left l ha.le
    have hi := mul_le_mul_of_nonneg_left h ha.le
    cases V <;> simp only [Bool.false_eq_true,↓reduceIte] at lo hi ⊢ <;>
      apply abs_le.mpr <;> constructor <;> apply le_of_mul_le_mul_right _ hs <;>
      linarith [tune.1,tune.2,mul_pos he hs]
  obtain ⟨l,h⟩ := abs_le.mp baseline
  obtain ⟨u,v⟩ := abs_le.mp g
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] at u v ⊢
  · refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    exact ⟨fun _ => by linarith [(abs_le.mp hz).1],False.elim⟩
  · refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    exact ⟨fun _ => trivial,fun _ => by linarith [(abs_le.mp hz).2]⟩

end ThreeBody.EncounterBend
