module

public import SpatialKAM.Midpoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! The exact midpoint equation is locally invertible at the circular
configuration. Both signs have identity differential, including the
directions varying the fast actions. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Midpoint
open KAM.Planetary Set
open scoped Topology ContDiff

structure QuarticAt (G : Base → ℝ) (I : Fast) : Prop where
  analytic : ∀ z, AnalyticAt ℝ G (I,z)
  scale : ∀ (s : ℝ) z, G (I,s • z) = s^4 * G (I,z)

variable {G : Base → ℝ} {I : Fast}

theorem analytic_cubic {x : Base} (h : AnalyticAt ℝ G x) : AnalyticAt ℝ (cubic G) x :=
  ((ContinuousLinearMap.snd ℝ Fast (Phase 3)).analyticAt _).comp
    ((proj.analyticAt _).comp (analytic_field G h))

namespace QuarticAt
variable (h : QuarticAt G I)
include h

private theorem slow_derivative (z w : Phase 3) (a : ℝ) :
    HasDerivAt (fun t : ℝ => G (I, a • (z + t • w)))
      (a * fderiv ℝ G (I,a • z) (0,w)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (I, a • (z + t • w))) (a • ((0,w) : Base)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) I).prodMk
      ((((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z).const_smul a)
  have he := (h.analytic (a • z)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  rw [map_smul, smul_eq_mul] at he
  exact he

theorem derivative_scale (z w : Phase 3) (a : ℝ) :
    fderiv ℝ G (I,a • z) (0,w) = a^3 * fderiv ℝ G (I,z) (0,w) := by
  have aux (v : Phase 3) (s : ℝ) (hs : s ≠ 0) :
      fderiv ℝ G (I,s • v) (0,w) = s^3 * fderiv ℝ G (I,v) (0,w) := by
    have h1 : HasDerivAt (fun t : ℝ => G (I,v + t • w)) (fderiv ℝ G (I,v) (0,w)) 0 := by
      simpa using h.slow_derivative v w 1
    have h2 := h.slow_derivative v w s
    simp_rw [h.scale s] at h2
    apply mul_left_cancel₀ hs
    rw [h2.unique (h1.const_mul _)]
    ring
  by_cases ha : a = 0
  · have he := aux 0 2 two_ne_zero
    rw [ha, zero_smul, zero_pow (by decide : 3 ≠ 0), zero_mul]
    rw [smul_zero] at he
    linarith
  exact aux z a ha

theorem cubic_scale (z : Phase 3) (a : ℝ) : cubic G (I,a • z) = a^3 • cubic G (I,z) := by
  ext j
  · let v : Active := (Pi.single (Fin.natAdd 2 j) 1, 0)
    change -fderiv ℝ G _ (proj v) = a^3 * -fderiv ℝ G _ (proj v)
    have hv : proj v = (0,(proj v).2) := rfl
    rw [hv, h.derivative_scale, mul_neg]
  · let v : Active := (0, Pi.single (Fin.natAdd 2 j) 1)
    change fderiv ℝ G _ (proj v) = a^3 * fderiv ℝ G _ (proj v)
    have hv : proj v = (0,(proj v).2) := by
      exact Prod.ext (by funext i; fin_cases i <;> fin_cases j <;> rfl) rfl
    rw [hv, h.derivative_scale]

theorem zero : cubic G (I,0) = 0 := by simpa using h.cubic_scale 0 0

theorem stationary (a : ℝ) : side G a (I,0) = (I,0) := by simp [side_eq, h.zero]

end QuarticAt

theorem analytic_side (a : ℝ) {x : Base} (h : AnalyticAt ℝ G x) :
    AnalyticAt ℝ (side G a) x :=
  analyticAt_id.add ((analyticAt_const (v := a)).smul ((proj.analyticAt _).comp (analytic_field G h)))

theorem flat (h : ∀ᶠ J in 𝓝 I, QuarticAt G J) : HasFDerivAt (cubic G) (0 : Base →L[ℝ] Phase 3) (I,0) := by
  have hd := (analytic_cubic (h.self_of_nhds.analytic 0)).differentiableAt.hasFDerivAt
  suffices fderiv ℝ (cubic G) (I,0) = 0 by rwa [this] at hd
  apply ContinuousLinearMap.ext
  intro v
  let A := fun s : ℝ => I + s • v.1
  have ha : HasDerivAt A v.1 0 := by
    simpa [A] using ((hasDerivAt_id' (0 : ℝ)).smul_const v.1).const_add I
  have ha0 : A 0 = I := by simp [A]
  have hb : HasDerivAt (fun s : ℝ => (A s, s • v.2)) v 0 := by
    simpa using ha.prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const v.2)
  have hd' := hd.comp_hasDerivAt_of_eq 0 hb (by simp [ha0])
  have hc := (analytic_cubic (h.self_of_nhds.analytic v.2)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (ha.prodMk (hasDerivAt_const _ v.2)) (by simp [ha0])
  have hz : HasDerivAt (fun s : ℝ => s^3 • cubic G (A s,v.2)) 0 0 := by
    simpa [Function.comp_def] using! ((hasDerivAt_id' (0 : ℝ)).fun_pow 3).smul hc
  apply hd'.unique
  refine hz.congr_of_eventuallyEq ?_
  rw [← ha0] at h
  filter_upwards [ha.continuousAt.eventually h] with t ht
  exact ht.cubic_scale _ _

theorem side_derivative (h : ∀ᶠ J in 𝓝 I, QuarticAt G J) (a : ℝ) :
    HasFDerivAt (side G a) (ContinuousLinearEquiv.refl ℝ Base : Base →L[ℝ] Base) (I,0) := by
  let L := ContinuousLinearMap.inr ℝ Fast (Phase 3)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (I,(0 : Phase 3))).add
    ((L.hasFDerivAt.comp _ (flat h)).const_smul a)
  have he : side G a = id + a • (L ∘ cubic G) := by
    funext x
    exact Prod.ext (by simp [side_eq, L]) rfl
  rw [he]
  simpa using hd

theorem inverse (h : ∀ᶠ J in 𝓝 I, QuarticAt G J) (a : ℝ) :
    ∃ m : Base → Base, AnalyticAt ℝ m (I,0) ∧ m (I,0) = (I,0) ∧
      (∀ᶠ x in 𝓝 (I,(0 : Phase 3)), m (side G a x) = x) ∧
      ∀ᶠ x in 𝓝 (I,(0 : Phase 3)), side G a (m x) = x := by
  have ha : ContDiffAt ℝ ω (side G a) (I,0) :=
    (analytic_side a (h.self_of_nhds.analytic 0)).contDiffAt
  have hd := side_derivative h a
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := ha.hasStrictFDerivAt hd hn
  have ht := h.self_of_nhds.stationary a
  refine ⟨ha.localInverse hd hn, ?_, ?_, hs.eventually_left_inverse, ?_⟩
  · simpa only [ht] using (ha.to_localInverse hd hn).analyticAt
  · simpa only [ht] using ha.localInverse_apply_image hd hn
  · have he := hs.eventually_right_inverse
    rw [ht] at he
    exact he

end SpatialKAM.RPS.Midpoint
