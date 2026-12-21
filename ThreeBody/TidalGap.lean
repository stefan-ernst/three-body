module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-179. Fast divisors from two simultaneous approximants,
the obstruction from a shorter section, and the cost of a frozen
edge frame. The analytic normal form and rotation number are on paper. -/
@[expose] public section
namespace ThreeBody.TidalGap
open Real

private noncomputable def arc (x : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * (x^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ))

private theorem bound {x : ℝ} (hx : 0 ≤ x) (lt : x < 1) (k : ℕ) :
    arc x (2*k) ≤ arctan x ∧ arctan x ≤ arc x (2*k+1) := by
  let f (i : ℕ) := x^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ)
  have mono : Antitone f := by
    intro i j h
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx lt.le (by omega))
      (by positivity) (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hs : HasSum (fun i => (-1:ℝ)^i * f i) (arctan x) := by
    simpa only [f, mul_div_assoc] using
      Real.hasSum_arctan (x := x) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx])
  exact ⟨mono.alternating_series_le_tendsto hs.tendsto_sum_nat k,
    mono.tendsto_le_alternating_series hs.tendsto_sum_nat k⟩

private theorem bracket {x l u a b : ℝ} (k : ℕ) (hl : 0 ≤ l) (hu : u < 1)
    (h : l ≤ x ∧ x ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : a * (2*3.14159265358979323847) ≤ arc l (2*k))
    (hi : arc u (2*k+1) ≤ b * (2*3.14159265358979323846)) :
    a ≤ arctan x / (2*π) ∧ arctan x / (2*π) ≤ b := by
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have lu := h.1.trans h.2
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith [pi_lt_d20]) ha).trans
    (lo.trans ((bound hl (lu.trans_lt hu) k).1.trans (arctan_mono h.1))),
    (arctan_mono h.2).trans ((bound (hl.trans lu) hu k).2.trans
      (hi.trans (mul_le_mul_of_nonneg_left (by linarith [pi_gt_d20]) hb)))⟩

private theorem row {x y : ℝ} {a b m : ℤ} (p r q : ℤ)
    (len : |a| + |b| ≤ 67) (rel : a*x + b*y = (m : ℝ))
    (hx : |p - q*x| ≤ (0.014 : ℝ)) (hy : |r - q*y| ≤ (0.014 : ℝ)) :
    p*a + r*b = q*m := by
  have size : |(a:ℝ)| + |(b:ℝ)| ≤ 67 := by exact_mod_cast len
  have eq : ((p*a + r*b - q*m : ℤ) : ℝ) = a*(p-q*x) + b*(r-q*y) := by
    push_cast
    rw [← rel]
    ring
  have h : |((p*a + r*b - q*m : ℤ) : ℝ)| < 1 := by
    rw [eq]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul, abs_mul]
    linarith only [size, mul_le_mul_of_nonneg_left hx (abs_nonneg (a:ℝ)),
      mul_le_mul_of_nonneg_left hy (abs_nonneg (b:ℝ))]
  have hi : |p*a + r*b - q*m| < 1 := by exact_mod_cast h
  have := abs_lt.mp hi
  omega

/-- Turns of the two eigenvalues with positive imaginary part.
Signed indices allow either choice of canonical orientation. -/
private theorem fast {x y : ℝ}
    (hx : 0.00842271 ≤ x ∧ x ≤ 0.00842274)
    (hy : 0.29809251 ≤ y ∧ y ≤ 0.29809254)
    (a b m : ℤ) (len : |a| + |b| ≤ 67) (rel : a*x + b*y = (m : ℝ)) :
    a = 0 ∧ b = 0 ∧ m = 0 := by
  have h := row 7 248 832 len rel (by norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (by norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have g := row 42 1486 4985 len rel (by norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (by norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have key : 49*a + 72*b = 0 := by omega
  have factor : a = 72*(-17*a-25*b) := by omega
  have sm := abs_le.mp (show |a| ≤ 67 by linarith [abs_nonneg b])
  omega

/-- CAPD `result/eight.tex` boxes, in units of 10⁻⁸. The second
eigenvalue is in quadrant II, so use a quarter turn plus arctangent. -/
theorem archive {x y z w : ℝ}
    (hx : 99859998 ≤ x ∧ x ≤ 99859999) (hy : 5289684 ≤ y ∧ y ≤ 5289685)
    (hz : 29759666 ≤ z ∧ z ≤ 29759667) (hw : 95469169 ≤ w ∧ w ≤ 95469170)
    (a b m : ℤ) (len : |a| + |b| ≤ 67)
    (rel : a * (arctan (y/x) / (2*π)) + b * (1/4 + arctan (z/w) / (2*π)) = (m : ℝ)) :
    a = 0 ∧ b = 0 ∧ m = 0 := by
  apply fast _ _ a b m len rel
  · have h : 5289684/99859999 ≤ y/x ∧ y/x ≤ 5289685/99859998 := by
      rw [le_div_iff₀ (by linarith : 0 < x), div_le_iff₀ (by linarith : 0 < x)]
      constructor <;> linarith
    apply bracket 2 (by norm_num) (by norm_num) h <;> norm_num [arc, Finset.sum_range_succ]
  · have h : 29759666/95469170 ≤ z/w ∧ z/w ≤ 29759667/95469169 := by
      rw [le_div_iff₀ (by linarith : 0 < w), div_le_iff₀ (by linarith : 0 < w)]
      constructor <;> linarith
    have h' : 0.04809251 ≤ arctan (z/w) / (2*π) ∧ arctan (z/w) / (2*π) ≤ 0.04809254 := by
      apply bracket 4 (by norm_num) (by norm_num) h <;> norm_num [arc, Finset.sum_range_succ]
    constructor <;> linarith

/-- `α` and `ζ` are the pairings of the same integer label with the
long and short base translations. Line rotations use half-turns.
The two congruences are equivalent, not just a count of possible lifts. -/
theorem root {α ζ r : ℝ} {M p m : ℤ} (pos : 0 < M)
    (base : M*ζ = α + p) (label : M*r = α + m) :
    (∃ l : ℤ, r = ζ + l) ↔ M ∣ m-p := by
  have ne : (M:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l, ?_⟩
    have eq : (m:ℝ) - p = M*l := by rw [hl, mul_add] at label; linarith
    exact_mod_cast eq
  · rintro ⟨l,hl⟩
    refine ⟨l, mul_left_cancel₀ ne ?_⟩
    have eq : (m:ℝ) - p = M*l := by exact_mod_cast hl
    rw [mul_add]
    linarith

/-- The displacement at the far parameter cannot be strictly positive
in every direction on a zero-drift level. `K` bounds the loss from
changing projective coordinates, and `s` bounds the edge shear. -/
theorem width {X : Type*} (f g : X → ℝ) (c K s d : ℝ)
    (speed : 0 < c) (cost : 0 ≤ K)
    (edge : ∀ x, -s ≤ f x) (advance : ∀ x, c*d ≤ K*(g x - f x))
    (same : ¬ ∀ x, 0 < g x) :
    d ≤ K*s/c := by
  by_contra! large
  rw [div_lt_iff₀ speed] at large
  apply same
  intro x
  by_contra! h
  have sub : g x - f x ≤ s := by linarith [edge x]
  linarith [mul_le_mul_of_nonneg_left sub cost, advance x]

end ThreeBody.TidalGap
