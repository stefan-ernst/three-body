module

public import ThreeBody.RateRefinement
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-161 / R17d. Two rates from the reduced elliptic equilibrium.
Finite estimates for normalizing the jet, checking a noncanonical
frame and integrating the third (physical) angle. -/
@[expose] public noncomputable section
namespace ThreeBody.KickSpectrum
open Real

/-- Match the horizontal and vertical acceleration coefficients of
the outer and middle bodies, with clockwise angular momentum one. -/
theorem forces (μ r d z : ℝ) (hr : 0 < r) (hd : 0 < d) (hμ : μ < 1) :
    let m := 4*(1-μ)
    let c := μ/(2*m+μ)
    let du := 1/r^3 - (1-μ)/r^2 - μ*r/d^3
    let dw := -(8-7*μ)*z/d^3
    du - 1/r^3 = m*(-2*r)/(2*r)^3 - μ*r/d^3 ∧
    -c*dw = μ*z/d^3 ∧ (1-c)*dw = -2*m*z/d^3 := by
  intro m c du dw
  have pos : 0 < 2*m+μ := by unfold m; linarith
  unfold du dw c
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold m <;> ring

variable {w : ℝ} {p q : ℤ}

private theorem nonzero (irr : Irrational w) (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    (a:ℝ) - b*w ≠ 0 := by
  by_cases h : b = 0
  · simpa [h] using (show (a:ℝ) ≠ 0 by exact_mod_cast nz.resolve_right (not_not.mpr h))
  intro eq
  apply irr.ne_rational a b
  rw [eq_div_iff (by exact_mod_cast h : (b:ℝ) ≠ 0)]
  linarith

/-- A single divisor bound for the homological equations and for
the nonconstant part of the angle, without a further torus hypothesis. -/
theorem divisor (irr : Irrational w) (hw : |w| ≤ 3) (hq : 0 < q)
    (sq : q*w^2 = (p:ℝ)) (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 3*q*(|(a:ℝ)|+|(b:ℝ)|)*|(a:ℝ)+b*w| := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have id : ((q*a^2-p*b^2 : ℤ):ℝ) = q*((a:ℝ)-b*w)*(a+b*w) := by
    push_cast
    rw [← sq]
    ring
  have plus : (a:ℝ)+b*w ≠ 0 := by
    simpa using nonzero irr a (-b) (by simpa)
  have ne : q*a^2-p*b^2 ≠ 0 := by
    have hh := id.symm ▸ (mul_ne_zero (mul_ne_zero qp.ne' (nonzero irr a b nz)) plus :
      q*((a:ℝ)-b*w)*(a+b*w) ≠ 0)
    exact_mod_cast hh
  have hl : (1:ℝ) ≤ |((q*a^2-p*b^2 : ℤ):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |q*a^2-p*b^2| by have := abs_pos.mpr ne; omega)
  rw [id, abs_mul] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [abs_mul, abs_of_pos qp, mul_comm 3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) qp.le
  rw [abs_mul]
  nlinarith [abs_nonneg (a:ℝ), abs_nonneg (b:ℝ)]

theorem shifted (irr : Irrational w) (hw : |w| ≤ 3) (hq : 0 < q)
    (sq : q*w^2 = (p:ℝ)) (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) {D x y δ : ℝ}
    (len : |(a:ℝ)|+|(b:ℝ)| ≤ D) (hx : |x-1| ≤ δ) (hy : |y-w| ≤ δ)
    (small : 6*q*D^2*δ ≤ 1) :
    1 ≤ 6*q*D*|(a:ℝ)*x+b*y| := by
  have hd := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans len
  have err : |(a:ℝ)*x+b*y-(a+b*w)| ≤ D*δ := by
    rw [show (a:ℝ)*x+b*y-(a+b*w) = a*(x-1)+b*(y-w) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right len ((abs_nonneg _).trans hx))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have lift : |(a:ℝ)+b*w| ≤ |(a:ℝ)*x+b*y|+D*δ := by
    rw [abs_sub_comm] at err
    linarith [abs_sub_abs_le_abs_sub ((a:ℝ)+b*w) (a*x+b*y)]
  have h := mul_le_mul len lift (abs_nonneg _) hd
  linarith [divisor irr hw hq sq a b nz, mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (q:ℝ))]

/-- Prefix budgeting after removing the quadratic part. `g` controls
the substituted cubic tail, `u` the change, `z` the resonant field.
There is one factor of D in the inverse divisor, one in differentiation. -/
theorem jet_budget {C D r : ℝ} (hc : 0 < C) (hd : 1 ≤ D) (hr : 0 < r)
    (small : 16*C*D^2*r^2 ≤ 1) (u z g : ℕ → ℝ)
    (u0 : u 0 = 0) (z0 : z 0 = 0)
    (step : ∀ j, u j ≤ r → 0 ≤ u j → 0 ≤ z j →
      g j ≤ C*r^3 ∧ 0 ≤ u (j+1) ∧ 0 ≤ z (j+1) ∧
      u (j+1) ≤ 4*D*(g j + D/r*u j*z j) ∧
      z (j+1) ≤ g j + D/r*u j*z j) (n : ℕ) :
    0 ≤ u n ∧ 0 ≤ z n ∧ u n ≤ 8*D*C*r^3 ∧ z n ≤ 2*C*r^3 := by
  have dp : 0 < D := by linarith
  induction n with
  | zero => rw [u0,z0]; exact ⟨le_rfl,le_rfl,by positivity,by positivity⟩
  | succ n ih =>
    obtain ⟨hu,hz,bu,bz⟩ := ih
    have gain : D/r*u n ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_left bu (by positivity : 0 ≤ D/r)).trans ?_
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right small hr.le]
    have room : u n ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr] at gain
      nlinarith
    obtain ⟨hg,h1,h2,h3,h4⟩ := step n room hu hz
    have rhs : g n + D/r*u n*z n ≤ 2*C*r^3 := by
      linarith [mul_le_mul_of_nonneg_right gain hz]
    exact ⟨h1,h2,h3.trans ((mul_le_mul_of_nonneg_left rhs
      (by positivity : 0 ≤ 4*D)).trans_eq (by ring)),h4.trans rhs⟩

section Frame
variable {A : Type*} [NormedRing A]

/-- A variation along the pair of opposite phase directions preserves
the product to first order, even if one coordinate vanishes. -/
theorem nilpotent {ι : Type*} (x y : ι → ℂ) (B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (v : (ι → ℂ) × (ι → ℂ)) :
    let d := fun w : (ι → ℂ) × (ι → ℂ) => fun i => w.1 i*y i + x i*w.2 i
    let S := fun w => (fun i => x i * B (d w) i, fun i => -y i * B (d w) i)
    S (S v) = 0 := by
  intro d S
  have zero : d (S v) = 0 := by
    funext i
    simp only [d,S,Pi.zero_apply]
    ring
  change (fun i => x i * B (d (S v)) i, fun i => -y i * B (d (S v)) i) = 0
  simp [zero]
  rfl

/-- Transport a linearized normal solution without assuming the
polynomial coordinate change is symplectic. -/
theorem transport (W W' B L R : A) :
    W'*R + W*(B*R) - L*(W*R) = (W'+W*B-L*W)*R := by noncomm_ring

/-- `P'` and `Q'` denote the time derivatives. The right-inverse
defect and its derivative suffice for the adjoint test, provided the
left-inverse defect is also small. -/
theorem adjoint (P Q P' Q' L : A) (left : ‖1-Q*P‖ ≤ 1/2) :
    ‖Q'+Q*L‖ ≤ 2*‖Q‖*(‖P'*Q+P*Q'‖ + ‖P'-L*P‖*‖Q‖ + 2*‖L‖*‖1-P*Q‖) := by
  let V := Q'+Q*L
  have id : P*V = (P'*Q+P*Q') - (P'-L*P)*Q + (L*(1-P*Q) - (1-P*Q)*L) := by
    unfold V
    noncomm_ring
  have pv : ‖P*V‖ ≤ ‖P'*Q+P*Q'‖ + ‖P'-L*P‖*‖Q‖ + 2*‖L‖*‖1-P*Q‖ := by
    rw [id]
    refine (norm_add_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add le_rfl (norm_mul_le ..))) ?_)
    refine (norm_sub_le ..).trans ?_
    linarith [norm_mul_le L (1-P*Q), norm_mul_le (1-P*Q) L]
  have err := (norm_mul_le (1-Q*P) V).trans (mul_le_mul_of_nonneg_right left (norm_nonneg _))
  rw [sub_mul, one_mul, mul_assoc] at err
  change ‖V‖ ≤ _
  linarith [norm_sub_norm_le V (Q*(P*V)), norm_mul_le Q (P*V),
    mul_le_mul_of_nonneg_left pv (norm_nonneg Q)]

end Frame

/-- A clock primitive with its zero label already removed. No time
horizon or mutual separation of the lines appears in the answer. -/
theorem clock {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (c : ι → ℂ)
    (irr : Irrational w) (hw : |w| ≤ 3) (hq : 0 < q) (sq : q*w^2 = (p:ℝ))
    {D x y δ : ℝ} (nz : ∀ i ∈ s, a i ≠ 0 ∨ b i ≠ 0)
    (len : ∀ i ∈ s, |(a i:ℝ)|+|(b i:ℝ)| ≤ D)
    (hx : |x-1| ≤ δ) (hy : |y-w| ≤ δ) (small : 6*q*D^2*δ ≤ 1) (t : ℝ) :
    let f := fun i => (a i:ℝ)*x + b i*y
    ‖∑ i ∈ s, c i * (Complex.exp (↑(f i*t) * Complex.I) - 1) /
      (↑(f i) * Complex.I)‖ ≤ 12*q*D*∑ i ∈ s, ‖c i‖ := by
  intro f
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ (fun i hi => ?_)
  have gap : 1 ≤ 6*q*D*|f i| :=
    shifted irr hw hq sq _ _ (nz i hi) (len i hi) hx hy small
  have pos : 0 < |f i| := lt_of_le_of_ne (abs_nonneg _) (by
    intro h
    rw [← h,mul_zero] at gap
    norm_num at gap)
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, div_le_iff₀ pos]
  have unit : ‖Complex.exp (↑(f i*t) * Complex.I) - 1‖ ≤ 2 :=
    (norm_sub_le ..).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  linarith [mul_le_mul_of_nonneg_left gap (norm_nonneg (c i)),
    mul_le_mul_of_nonneg_left unit (norm_nonneg (c i))]

end ThreeBody.KickSpectrum
