module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-240 / R20l. A two-ended bound on the rescaled dilation and
spin, and a primitive majorizing the time in a binary-regular clock.
`x` is the fourth root of the centered moment of inertia. -/
@[expose] public noncomputable section
namespace ThreeBody.PerimeterClock
open Set

variable {x D U W : ℝ → ℝ} {E j B t a b : ℝ}

/-- If the score crosses its ceiling, the signed excess times dilation
has strictly positive derivative wherever the score is too high. -/
private theorem barrier {F f d : ℝ → ℝ}
    (df : ∀ s ∈ Icc a b, HasDerivAt F (f s) s)
    (dd : ∀ s ∈ Icc a b, HasDerivAt D (d s) s)
    (left : F a ≤ B) (right : F b ≤ B)
    (push : ∀ s ∈ Icc a b, B < F s → 0 ≤ f s * D s ∧ 0 < d s)
    (ht : t ∈ Icc a b) : F t ≤ B := by
  let g := fun s => max (F s - B) 0 * D s
  have cf : ContinuousOn F (Icc a b) :=
    fun s h => (df s h).continuousAt.continuousWithinAt
  have clip : Continuous (fun r : ℝ => max (r-B) 0) := by fun_prop
  have cg : ContinuousOn g (Icc a b) :=
    (clip.comp_continuousOn cf).mul (fun s h => (dd s h).continuousAt.continuousWithinAt)
  have interiorHigh (s) (hs : s ∈ Icc a b) (h : B < F s) : s ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hs.1 (by rintro rfl; exact h.not_ge left),
     lt_of_le_of_ne hs.2 (by rintro rfl; exact h.not_ge right)⟩
  have dg (s) (hs : s ∈ Icc a b) (h : B < F s) :
      ∃ u, 0 < u ∧ HasDerivAt g u s := by
    obtain ⟨h₁,h₂⟩ := push s hs h
    refine ⟨_,add_pos_of_nonneg_of_pos h₁ (mul_pos (sub_pos.mpr h) h₂),?_⟩
    apply (((df s hs).sub_const B).fun_mul (dd s hs)).congr_of_eventuallyEq
    filter_upwards [(df s hs).continuousAt.eventually (lt_mem_nhds h)] with r hr
    exact congrArg (· * D r) (max_eq_left (sub_nonneg.mpr (le_of_lt hr)))
  have vanish (s) (hs : s ∈ Icc a b) : g s = 0 := by
    obtain ⟨r,hr,top⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ (cg.pow 2)
    have le : g s ^ 2 ≤ g r ^ 2 := top hs
    by_contra ne
    have nr : g r ≠ 0 := by intro hz; rw [hz] at le; nlinarith [sq_pos_of_ne_zero ne]
    have high : B < F r := by
      by_contra! h
      exact nr (by simp [g,max_eq_right (sub_nonpos.mpr h)])
    obtain ⟨u,hu,der⟩ := dg r hr high
    obtain ⟨l,w⟩ := interiorHigh r hr high
    have eq := (top.isLocalMax (Icc_mem_nhds l w)).hasDerivAt_eq_zero (der.pow 2)
    simp [nr,hu.ne'] at eq
  by_contra! high
  obtain ⟨l,r⟩ := interiorHigh t ht high
  obtain ⟨u,hu,der⟩ := dg t ht high
  have zero : HasDerivAt g 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds l r] with s hs using vanish s hs
  exact hu.ne (zero.unique der)

def score (x D : ℝ → ℝ) (j E s : ℝ) :=
  (D s ^ 2 + j) / x s ^ 2 - 2*E*x s ^ 2

variable (pos : ∀ s ∈ Icc a b, 0 < x s)
  (dx : ∀ s ∈ Icc a b, HasDerivAt x (D s/(2*x s^3)) s)
  (dd : ∀ s ∈ Icc a b, HasDerivAt D (2*E+U s) s)
  (reserve : ∀ s ∈ Icc a b, D s^2+j ≤ 2*(E+U s)*x s^4)

include pos dx dd reserve in
theorem ceiling (left : score x D j E a ≤ B) (right : score x D j E b ≤ B)
    (floor : ∀ s ∈ Icc a b, -4*E*x s^2 ≤ B)
    (ht : t ∈ Icc a b) : score x D j E t ≤ B := by
  let f := fun s => D s * (2*(E+U s)*x s^4 - (D s^2+j)) / x s^6
  have df (s) (h : s ∈ Icc a b) : HasDerivAt (score x D j E) (f s) s := by
    have hp := pos s h
    have dr := (dx s h).fun_pow 2
    apply (((((dd s h).fun_pow 2).add_const j).fun_div dr (pow_ne_zero 2 hp.ne')).fun_sub
      (dr.const_mul (2*E))).congr_deriv
    unfold f
    field_simp
    ring
  refine barrier df dd left right (fun s h high => ?_) ht
  have hp := pos s h
  constructor
  · have h₁ := sub_nonneg.mpr (reserve s h)
    unfold f
    rw [div_mul_eq_mul_div,show D s * (2*(E+U s)*x s^4 - (D s^2+j)) * D s =
      D s^2 * (2*(E+U s)*x s^4 - (D s^2+j)) by ring]
    positivity
  · have h₁ := (floor s h).trans_lt high
    unfold score at h₁
    rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)] at h₁
    apply pos_of_mul_pos_left _ (show 0 ≤ x s^4 by positivity)
    linarith [reserve s h]

def price (x D : ℝ → ℝ) (E C l s : ℝ) :=
  D s / x s * (1 + (Real.log (x s^2) - l)/2) + C * (D s - 2*E*s)

include pos dx dd in
/-- A logarithmic weight pays for the square of normalized dilation.
`C` only needs to dominate the negative-energy error. -/
theorem weighted {C l : ℝ}
    (radial : ∀ s ∈ Icc a b, D s^2 ≤ 2*(E+U s)*x s^4)
    (low : ∀ s ∈ Icc a b, l ≤ Real.log (x s^2))
    (cost : ∀ s ∈ Icc a b, -E * (2 + (Real.log (x s^2)-l)/2) ≤ C * U s * x s)
    (dw : ∀ s ∈ Icc a b, HasDerivAt W (U s / x s) s)
    (hab : a ≤ b) :
    W b - W a ≤ price x D E C l b - price x D E C l a := by
  let z := fun s => Real.log (x s^2) - l
  let y := fun s => (2*E+U s)/x s - D s^2/(2*x s^5)
  let p := fun s => y s*(1+z s/2) + D s^2/(2*x s^5) + C*U s - U s/x s
  have der (s) (h : s ∈ Icc a b) :
      HasDerivAt (fun r => price x D E C l r - W r) (p s) s := by
    have hp := pos s h
    have dy := (dd s h).fun_div (dx s h) hp.ne'
    have dz := (((((dx s h).fun_pow 2).log (pow_ne_zero 2 hp.ne')).sub_const l).div_const 2).const_add 1
    have dc := ((dd s h).fun_sub ((hasDerivAt_id' s).const_mul (2*E))).const_mul C
    apply (((dy.fun_mul dz).fun_add dc).fun_sub (dw s h)).congr_deriv
    unfold p y z
    field_simp
    ring
  have bound (s) (h : s ∈ Icc a b) : 0 ≤ p s := by
    have hp := pos s h
    have hz : 0 ≤ z s := sub_nonneg.mpr (low s h)
    have h₁ : E/x s ≤ y s := by
      unfold y
      field_simp
      linarith [radial s h]
    have h₂ : -E/x s * (2+z s/2) ≤ C*U s := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      exact cost s h
    have h₃ : y s + D s^2/(2*x s^5) = 2*(E/x s) + U s/x s := by unfold y; ring
    rw [neg_div] at h₂
    unfold p
    linarith [mul_le_mul_of_nonneg_right h₁ hz]
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun s h => (der s h).continuousAt.continuousWithinAt)
    (fun s h => (der s (interior_subset h)).hasDerivWithinAt)
    (fun s h => bound s (interior_subset h))
  linarith [mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

end ThreeBody.PerimeterClock
