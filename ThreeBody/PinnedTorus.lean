module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-56. A finite-date verifier for a Fourier candidate. The inverse
frame satisfies a left adjoint equation up to a residual. Its product
with the error loses the entire linear term, even for a nonconstant
coefficient. The test does not assume an invariant torus exists. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PinnedTorus
open Set Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the frequency line, the frequency correction is a secular
variation. The `v` terms disappear without a twist assumption. -/
theorem secular {h v : ℝ → E} {t : ℝ} {A : E →L[ℝ] E} {r : E}
    (dh : HasDerivAt h (A (h t) - v t + r) t)
    (dv : HasDerivAt v (A (v t)) t) :
    HasDerivAt (fun s => h s + s • v s) (A (h t + t • v t) + r) t := by
  convert dh.add ((hasDerivAt_id' t).smul dv) using 1
  simp
  abel

open Finset in
/-- Gram bound after rescaling the proof interval to `[0,1]`.
`a` is the squared coefficient norm in each frequency block; `cross`
is the real off-block contribution, extended by zero on the diagonal. -/
theorem gram {ι : Type*} (s : Finset ι) (a diag : ι → ℝ) (cross : ι → ι → ℝ)
    {c δ : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (block : ∀ i ∈ s, c*a i ≤ diag i)
    (off : ∀ i ∈ s, ∀ j ∈ s, -δ*(a i + a j) ≤ cross i j)
    (sep : 4*s.card*δ ≤ c) :
    c/2 * ∑ i ∈ s, a i ≤ (∑ i ∈ s, diag i) + ∑ i ∈ s, ∑ j ∈ s, cross i j := by
  have d := sum_le_sum block
  have o := sum_le_sum (s := s) fun i hi => sum_le_sum (off i hi)
  rw [← mul_sum] at d
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at o
  linarith [mul_le_mul_of_nonneg_right sep (sum_nonneg ha)]

theorem recover {P Q : E →L[ℝ] E} {M : ℝ} (x : E)
    (hp : ‖P‖ ≤ M) (inv : ‖1 - P * Q‖ ≤ 1/2) :
    ‖x‖ ≤ 2*M*‖Q x‖ := by
  have h := ((1 - P * Q) : E →L[ℝ] E).le_of_opNorm_le inv x
  change ‖x - P (Q x)‖ ≤ 1/2 * ‖x‖ at h
  linarith [P.le_of_opNorm_le hp (Q x), norm_le_norm_sub_add x (P (Q x))]

theorem adjoint {Q : ℝ → E →L[ℝ] E} {e : ℝ → E} {t : ℝ}
    {A R : E →L[ℝ] E} {b : E}
    (dq : HasDerivAt Q (R - Q t * A) t)
    (de : HasDerivAt e (A (e t) + b) t) :
    HasDerivAt (fun s => Q s (e s)) (R (e t) + Q t b) t := by
  convert dq.clm_apply de using 1
  simp
  abel

theorem verify {Q P : ℝ → E →L[ℝ] E} {e : ℝ → E}
    {A R : ℝ → E →L[ℝ] E} {b : ℝ → E} {T M r δ ε B : ℝ}
    (ht : 0 ≤ T) (hr : 0 < r) (hm : 0 ≤ M) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (ce : ContinuousOn e (Icc 0 T)) (cq : ContinuousOn Q (Icc 0 T))
    (dq : ∀ t ∈ Ico 0 T, HasDerivAt Q (R t - Q t * A t) t)
    (de : ∀ t ∈ Ico 0 T, HasDerivAt e (A t (e t) + b t) t)
    (init : ‖e 0‖ ≤ δ)
    (frame : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M ∧ ‖1 - P t * Q t‖ ≤ 1/2)
    (res : ∀ t ∈ Ico 0 T, ‖R t‖ ≤ ε)
    (rem : ∀ t ∈ Ico 0 T, ‖e t‖ < r → ‖b t‖ ≤ B)
    (test : 2*M*(M*δ + T*(ε*r + M*B)) < r) :
    ∀ t ∈ Icc 0 T, ‖e t‖ < r := by
  intro t h
  by_contra! bad
  let S := {u ∈ Icc 0 T | r ≤ ‖e u‖}
  have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const ce.norm
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ hu => hu.1)
  obtain ⟨u,hu,minimal⟩ := compact.exists_isLeast ⟨t,h,bad⟩
  have sub : Ico 0 u ⊆ Ico 0 T := Ico_subset_Ico_right hu.1.2
  have bound (v : ℝ) (hv : v ∈ Ico 0 u) : ‖R v (e v) + Q v (b v)‖ ≤ ε*r + M*B := by
    have hvT := sub hv
    have small : ‖e v‖ < r := lt_of_not_ge fun hg =>
      hv.2.not_ge (minimal ⟨Ico_subset_Icc_self hvT,hg⟩)
    exact (norm_add_le _ _).trans (add_le_add
      (((R v).le_of_opNorm_le (res v hvT) _).trans (mul_le_mul_of_nonneg_left small.le he))
      (((Q v).le_of_opNorm_le (frame v (Ico_subset_Icc_self hvT)).2.1 _).trans
        (mul_le_mul_of_nonneg_left (rem v hvT small) hm)))
  have d := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun v => Q v (e v))
    ((cq.clm_apply ce).mono (Icc_subset_Icc_right hu.1.2))
    (fun v hv => (adjoint (dq v (sub hv)) (de v (sub hv))).hasDerivWithinAt)
    bound u (right_mem_Icc.mpr hu.1.1)
  rw [sub_zero] at d
  have start := ((Q 0).le_of_opNorm_le (frame 0 ⟨le_rfl,ht⟩).2.1 (e 0)).trans
    (mul_le_mul_of_nonneg_left init hm)
  have inc := mul_le_mul_of_nonneg_left hu.1.2 (show 0 ≤ ε*r + M*B by positivity)
  have last : ‖Q u (e u)‖ ≤ M*δ + T*(ε*r + M*B) := by
    linarith [norm_le_norm_sub_add (Q u (e u)) (Q 0 (e 0))]
  exact test.not_ge (hu.2.trans ((recover _ (frame u hu.1).1 (frame u hu.1).2.2).trans
    (mul_le_mul_of_nonneg_left last (by positivity))))

/-- A growing rotating mode is visible at one of two consecutive integer
dates. No equidistribution assumption on the sampling times is needed. -/
theorem two_dates (t a b : ℝ) :
    let x := a*cos t - b*sin t
    let y := a*cos (t+1) - b*sin (t+1)
    (a^2+b^2)*sin 1^2 = (x*sin 1)^2 + (x*cos 1-y)^2 := by
  dsimp
  rw [cos_add,sin_add]
  linear_combination -(a^2+b^2)*sin 1^2 * Real.sin_sq_add_cos_sq t

/-- The rotating shape block for outer masses 1 and middle mass 3/4
has a positive growth rate with a nonzero first component. -/
theorem growing : ∃ s a b : ℝ, 0 < s ∧ a ≠ 0 ∧
    (s^2-1-2*(11/4))*a - 2*s*b = 0 ∧
    2*s*a + (s^2-1+11/4)*b = 0 := by
  let f := fun s : ℝ => (s^2-1-2*(11/4))*(s^2-1+11/4)+4*s^2
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc (f := f) (a := 1) (b := 3)
    (by norm_num) (by unfold f; fun_prop) (show (0 : ℝ) ∈ Icc (f 1) (f 3) by
      norm_num [f])
  have pos : 0 < s := by linarith [hs.1]
  refine ⟨s,2*s,s^2-1-2*(11/4),pos,by positivity,by ring,?_⟩
  unfold f at h
  linarith

/-- After the symmetric tag has been factored, the derivative of its
moving node drops out at equal masses. No bound on `v` is needed. -/
theorem tag {m : ℝ} {x g : ℝ → E} {v : E}
    (dx : HasDerivAt x v m)
    (h : g =ᶠ[nhds m] (fun t => (t-m) • x t)) :
    HasDerivAt g (x m) m := by
  have d := ((hasDerivAt_id' m).sub_const m).smul dx
  apply HasDerivAt.congr_of_eventuallyEq _ h
  simpa using! d

end ThreeBody.PinnedTorus
