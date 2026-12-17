module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R11–12. Certify a finite date with two error monitors:
the symplectic tangent rows and the phase coordinates. Exact launch
relations control the unmonitored transverse component. -/
@[expose] public section
noncomputable section
namespace ThreeBody.LaunchRows

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Module LinearMap in
/-- Take `H = Ω⁻¹ Gᵀ`. The middle kernel is the radical, as a
subspace of the symplectic orthogonal. The identity counts twice
the isotropic capacity plus the Poisson rank. -/
theorem capacity [FiniteDimensional ℝ E] (G : E →ₗ[ℝ] F) (H : F →ₗ[ℝ] E)
    (rank : finrank ℝ (range H) = finrank ℝ (range G)) :
    finrank ℝ (ker G) + finrank ℝ (ker (G.comp (range H).subtype)) +
      finrank ℝ (range (G.comp H)) = finrank ℝ E := by
  have im : range (G.comp H) = range (G.comp (range H).subtype) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨H x, x, rfl⟩,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  rw [im]
  have a := G.finrank_range_add_finrank_ker
  have b := (G.comp (range H).subtype).finrank_range_add_finrank_ker
  omega

open Set

/-- The first monitor: the homogeneous part cancels in the pairing. -/
theorem pairing {L e : ℝ → E} {A : E →L[ℝ] E} (ω : E →L[ℝ] E →L[ℝ] ℝ)
    (ham : ∀ u v, ω (A u) v + ω u (A v) = 0) {t : ℝ} {r b : E}
    (dl : HasDerivAt L (A (L t) + r) t) (de : HasDerivAt e (A (e t) + b) t) :
    HasDerivAt (fun s => ω (L s) (e s)) (ω r (e t) + ω (L t) b) t := by
  convert (ω.hasFDerivAt.comp_hasDerivAt t dl).clm_apply de using 1
  · rfl
  change _ = ω (A (L t) + r) (e t) + ω (L t) (A (e t) + b)
  rw [map_add, add_apply, map_add]
  linarith [ham (L t) (e t)]

/-- `C` is a left inverse of the tangent columns `L`. Differentiating
`CL=1` removes the tangent contribution except for the column defect. -/
theorem phase {C : ℝ → E →L[ℝ] F} {L : ℝ → F →L[ℝ] E} {e : ℝ → E}
    {A : E →L[ℝ] E} {R : F →L[ℝ] E} {B : E →L[ℝ] F} {b : E} {t : ℝ}
    (inv : ∀ s, ∀ u, C s (L s u) = u)
    (dc : HasDerivAt C B t) (dl : HasDerivAt L (A.comp (L t) + R) t)
    (de : HasDerivAt e (A (e t) + b) t) :
    HasDerivAt (fun s => C s (e s))
      ((B + (C t).comp A) (e t - L t (C t (e t))) -
       C t (R (C t (e t))) + C t b) t := by
  let u := C t (e t)
  have h := dc.clm_apply (dl.clm_apply (hasDerivAt_const t u))
  simp only [map_zero, add_zero, inv, add_apply,
    ContinuousLinearMap.comp_apply] at h
  have z := h.unique (hasDerivAt_const t u)
  convert dc.clm_apply de using 1
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub, map_add]
  simp only [map_add, u] at z
  rw [← sub_eq_zero]
  convert congrArg Neg.neg z using 1 <;> abel

private theorem drift {x dx : ℝ → F} {u T a D : ℝ}
    (hu : u ∈ Icc 0 T) (cx : ContinuousOn x (Icc 0 T))
    (hx : ‖x 0‖ ≤ a) (hd : 0 ≤ D)
    (dx' : ∀ s ∈ Ico 0 u, HasDerivAt x (dx s) s ∧ ‖dx s‖ ≤ D) :
    ‖x u‖ ≤ a + T*D := by
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (cx.mono (Icc_subset_Icc_right hu.2))
    (fun s hs => (dx' s hs).1.hasDerivWithinAt) (fun s hs => (dx' s hs).2)
    u (right_mem_Icc.mpr hu.1)
  rw [sub_zero] at h
  linarith [norm_le_norm_sub_add (x u) (x 0), mul_le_mul_of_nonneg_right hu.2 hd]

omit [NormedSpace ℝ E] in
/-- Triangular first-exit test. Bounds on rates need only hold strictly
inside the tube; recovery at its boundary suffices. -/
theorem verify {e : ℝ → E} {y z dy dz : ℝ → F} {T r a D P Q R M : ℝ}
    (ht : 0 ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ D) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hm : 0 ≤ M)
    (ce : ContinuousOn e (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (cz : ContinuousOn z (Icc 0 T)) (init : ‖e 0‖ < r)
    (iy : ‖y 0‖ ≤ a) (iz : ‖z 0‖ ≤ a)
    (rate : ∀ s ∈ Ico 0 T, ‖e s‖ < r →
      (HasDerivAt y (dy s) s ∧ ‖dy s‖ ≤ D) ∧
      (HasDerivAt z (dz s) s ∧ ‖dz s‖ ≤ P + Q*‖y s‖))
    (recover : ∀ s ∈ Icc 0 T, ‖e s‖ = r → ‖e s‖ ≤ R + M*(‖y s‖ + ‖z s‖))
    (test : R + M*((a+T*D) + (a+T*(P+Q*(a+T*D)))) < r) :
    ∀ s ∈ Icc 0 T, ‖e s‖ < r := by
  intro t h
  by_contra! bad
  let S := {u ∈ Icc 0 T | ‖e u‖ = r}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq ce.norm continuousOn_const) (fun _ hu => hu.1)
  have hit (v : ℝ) (hv : v ∈ Icc 0 T) (big : r ≤ ‖e v‖) : ∃ w ∈ S, w ≤ v := by
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc hv.1
      (ce.norm.mono (Icc_subset_Icc_right hv.2)) (show r ∈ Icc _ _ from ⟨init.le,big⟩)
    exact ⟨w,⟨Icc_subset_Icc_right hv.2 hw,eq⟩,hw.2⟩
  obtain ⟨w,hw,_⟩ := hit t h bad
  obtain ⟨u,hu,first⟩ := compact.exists_isLeast ⟨w,hw⟩
  have sub : Ico 0 u ⊆ Ico 0 T := Ico_subset_Ico_right hu.1.2
  have rates (v : ℝ) (hv : v ∈ Ico 0 u) := rate v (sub hv) (by
    by_contra! big
    obtain ⟨s,hs,le⟩ := hit v (Ico_subset_Icc_self (sub hv)) big
    exact hv.2.not_ge ((first hs).trans le))
  have Y (v : ℝ) (hv : v ∈ Icc 0 u) : ‖y v‖ ≤ a+T*D :=
    drift (Icc_subset_Icc_right hu.1.2 hv) cy iy hd
      (fun s hs => (rates s (Ico_subset_Ico_right hv.2 hs)).1)
  have Z : ‖z u‖ ≤ a+T*(P+Q*(a+T*D)) := by
    refine drift hu.1 cz iz (by positivity) (dx := dz) ?_
    intro s hs
    obtain ⟨hsd,b⟩ := (rates s hs).2
    exact ⟨hsd,b.trans (by gcongr; exact Y s (Ico_subset_Icc_self hs))⟩
  exact test.not_ge (hu.2.ge.trans ((recover u hu.1 hu.2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (Y u (right_mem_Icc.mpr hu.1.1)) Z) hm))))

/-- Changing radial and vertical speed can preserve energy exactly
with a rational parameter, holding positions and spin fixed. -/
theorem conic {μ : ℝ} (h : 0 < μ) (v s : ℝ) :
    (v*(1-μ*s^2)/(1+μ*s^2))^2 + μ*(2*v*s/(1+μ*s^2))^2 = v^2 := by
  have : 0 < 1+μ*s^2 := by positivity
  field_simp
  ring

/-- In an eigenbasis of the return map the nonlinear remainder can be
made smaller than `δ |u|` on the cone. The multiplier may be negative. -/
theorem cone {u v u' v' l m K δ : ℝ} (hk : 0 ≤ K)
    (inside : |v| ≤ K*|u|) (ru : |u' - l*u| ≤ δ*|u|)
    (rv : |v' - m*v| ≤ δ*|u|)
    (gap : |m| * K + δ ≤ K*(|l| - δ)) :
    (|l| - δ)*|u| ≤ |u'| ∧ |u'| ≤ (|l| + δ)*|u| ∧ |v'| ≤ K*|u'| := by
  have lo := abs_sub_abs_le_abs_sub (l*u) u'
  rw [abs_sub_comm (l*u), abs_mul] at lo
  have hi := abs_sub_abs_le_abs_sub u' (l*u)
  rw [abs_mul] at hi
  have sv := abs_sub_abs_le_abs_sub v' (m*v)
  rw [abs_mul] at sv
  have low : (|l| - δ)*|u| ≤ |u'| := by linarith
  refine ⟨low, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_left low hk,
    mul_le_mul_of_nonneg_right gap (abs_nonneg u),
    mul_le_mul_of_nonneg_left inside (abs_nonneg m)]

/-- Early energy and full energy cannot have the required contrast
when the same coefficient budget controls both Gram matrices. -/
theorem contrast {early full coeff margin c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (lower : c*coeff ≤ early) (upper : full ≤ C*coeff)
    (late : margin ≤ full) : c*margin ≤ C*early := by
  linarith [mul_le_mul_of_nonneg_left (late.trans upper) hc.le,
    mul_le_mul_of_nonneg_left lower hC]

end ThreeBody.LaunchRows
