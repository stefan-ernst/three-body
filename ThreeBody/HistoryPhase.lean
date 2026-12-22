module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Eliminate a fast phase in a transported form. The moving
spectral projections need not be orthogonal or have rank one. -/
@[expose] public section
namespace ThreeBody.HistoryPhase

section Algebra
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- The connection transports the individual projections. Only use
resolution of identity, the products, and their first derivatives. -/
theorem connection (P Q : ι → R) (total : ∑ i, P i = 1)
    (pair : ∀ i j, P i * P j = if i = j then P i else 0)
    (diff : ∀ i j, Q i * P j + P i * Q j = if i = j then Q i else 0) (k : ι) :
    (∑ i, Q i * P i) * P k - P k * (∑ i, Q i * P i) = Q k := by
  have diag (i) : P i * P i = P i := by simp [pair]
  have left : (∑ i, Q i * P i) * P k = Q k * P k := by
    rw [Finset.sum_mul]
    simp [mul_assoc, pair, mul_ite]
  have term (i) : P k * (Q i * P i) =
      (if k = i then Q k * P i else 0) - Q k * P i := by
    have h := congrArg (fun a => a * P i) (diff k i)
    simp only [add_mul, mul_assoc, diag, ite_mul, zero_mul] at h
    exact eq_sub_of_add_eq' h
  rw [left, Finset.mul_sum]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total]
  simp

/-- All variables here include their powers of the small parameter.
`X` solves the mean off-block problem, `Y` the fast one, `J` is
retained. `slow` is the remaining derivative of `X+Y`. -/
theorem conjugate (D B R₀ X Y J fast slow : R)
    (solve : D*X-X*D + R₀ = J + fast) :
    (D+B+R₀)*(1+(X+Y)) - (fast+slow) - (1+(X+Y))*(D+B+J) =
      D*Y-Y*D + (B+R₀)*(X+Y) - (X+Y)*(B+J) - slow := by
  rw [show R₀ = J + fast - (D*X-X*D) from eq_sub_of_add_eq' solve]
  noncomm_ring

end Algebra

section Evolution
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Moving the projector to launch leaves no derivative, even when
an arbitrary commuting correction is added to the connection. -/
theorem fixed (U P W : ℝ → R) (t : ℝ) (K B : R)
    (back : HasDerivAt U (-(U t * (K+B))) t)
    (motion : HasDerivAt P (K*P t-P t*K) t)
    (forward : HasDerivAt W ((K+B)*W t) t)
    (block : B*P t = P t*B) :
    HasDerivAt (fun s => U s * P s * W s) 0 t := by
  rw [show K*P t-P t*K = (K+B)*P t-P t*(K+B) by
    rw [add_mul, mul_add, block]; noncomm_ring] at motion
  apply ((back.mul motion).mul forward).congr_deriv
  simp only [Pi.mul_apply]
  noncomm_ring

end Evolution

/-- Charge the *sum* of the retained terms and the remaining
perturbation, uniformly up to the chosen stopping index. -/
theorem reserve (r b : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, r (i+1) ≤ r i / 2)
    (keep : ∀ i < n, b (i+1) ≤ b i + r i) :
    b n + 2*r n ≤ b 0 + 2*r 0 ∧ 2^n * r n ≤ r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l,h⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      (fun i hi => keep i (Nat.lt_succ_of_lt hi))
    have s := step n (Nat.lt_succ_self n)
    constructor
    · linarith [keep n (Nat.lt_succ_self n)]
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2^n by positivity)]

/-- Inverse congruence in the sum of launch block norms discards
every imaginary phase, retaining the real logarithmic amplitudes. -/
theorem cancel {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ι → E →L[ℂ] E) (z : ι → ℂ) (x y : E)
    (pair : ∀ i j, P i (P j x) = if i = j then P i x else 0)
    (evolve : y = ∑ j, Complex.exp (z j) • P j x) :
    ∑ i, ‖P i x‖^2 = ∑ i, Real.exp (-2*(z i).re) * ‖P i y‖^2 := by
  apply Finset.sum_congr rfl
  intro i _
  have out : P i y = Complex.exp (z i) • P i x := by
    rw [evolve, map_sum]
    simp [map_smul, pair, smul_ite]
  rw [out, norm_smul, mul_pow, Complex.norm_exp, ← mul_assoc,
    sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    show -2*(z i).re + ((z i).re + (z i).re) = 0 by ring, Real.exp_zero, one_mul]

/-- Coefficient of `I` after one more derivative of the secular
bracket. `D` includes the fixed eccentricity squared. -/
theorem curvature (D c s d G : ℝ) (hd : d < c) (hg : 0 < G)
    (neg : D < 0) (unit : s^2+c^2 = 1) :
    0 > D * (-(G/2)*(7/8*2*d*s)*s + G*(7/8*(1-d*c))*c) := by
  apply mul_neg_of_neg_of_pos neg
  have h := congrArg (fun x => G*(7/8)*d*x) unit
  linarith only [h, mul_pos hg (sub_pos.mpr hd)]

open Set

/-- Reflection removes the linear term but not uniform curvature.
Apply also to the negated frequency for the opposite sign. -/
theorem reflected (f g : ℝ → ℝ) (c h σ : ℝ) (hh : 0 ≤ h)
    (first : ∀ x ∈ Icc (c-h) (c+h), HasDerivAt f (g x) x)
    (second : ∀ x ∈ Icc (c-h) (c+h), ∃ d, HasDerivAt g d x ∧ σ ≤ d) :
    σ*h^2 ≤ f (c+h) + f (c-h) - 2*f c := by
  have slope := (convex_Icc (c-h) (c+h)).mul_sub_le_image_sub_of_le_deriv (f := g)
    (C := σ) (fun x hx => (second x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (second x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      obtain ⟨d,der,le⟩ := second x (interior_subset hx)
      rwa [der.deriv])
  let F t := f (c+t) + f (c-t) - σ*t^2
  have grow (t) (ht : t ∈ Icc 0 h) : ∃ d, HasDerivAt F d t ∧ 0 ≤ d := by
    obtain ⟨lo,hi⟩ := ht
    have l : c-t ∈ Icc (c-h) (c+h) := ⟨by linarith, by linarith⟩
    have r : c+t ∈ Icc (c-h) (c+h) := ⟨by linarith, by linarith⟩
    have a := (first _ r).scomp t ((hasDerivAt_id' t).const_add c)
    have b := (first _ l).scomp t ((hasDerivAt_id' t).const_sub c)
    refine ⟨_,(a.fun_add b).fun_sub (((hasDerivAt_id' t).fun_pow 2).const_mul σ), ?_⟩
    norm_num
    linarith [slope _ l _ r (by linarith)]
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 h) (f := F)
    (fun t ht => (grow t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (grow t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨d,der,le⟩ := grow t (interior_subset ht)
      rwa [der.deriv])
  have bound := mono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp [F] at bound
  linarith

end ThreeBody.HistoryPhase
