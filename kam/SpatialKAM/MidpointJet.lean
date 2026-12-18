module

public import SpatialKAM.Cubic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! The midpoint substitution does not change the cubic jet. All jets
are evaluated at the circular configuration and at fixed fast action. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Midpoint
open KAM.Planetary
open scoped Topology

private theorem curve {X : Phase 3 → Phase 3} {y : ℝ → Phase 3} (z : Phase 3)
    (hx : ContDiffAt ℝ 3 X 0) (hd : fderiv ℝ X 0 = 0)
    (hs : ∀ t : ℝ, X (t • z) = t^3 • X z)
    (hy : ContDiffAt ℝ 3 y 0) (h0 : y 0 = 0)
    (he : y =ᶠ[𝓝 0] fun t : ℝ => t • z + (1/2 : ℝ) • X (y t)) :
    deriv (fun t : ℝ => t • z + X (y t)) 0 = z ∧
    iteratedDeriv 3 (fun t : ℝ => t • z + X (y t)) 0 = (6 : ℝ) • X z := by
  let f := fun t : ℝ => t • z
  have hf : ContDiffAt ℝ 3 f 0 := by unfold f; fun_prop
  have hf0 : f 0 = 0 := zero_smul _ _
  have hf' : HasDerivAt f z 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const z
  have hf2 : iteratedDeriv 2 f 0 = 0 := by
    unfold f
    rw [iteratedDeriv_smul_const (f := fun t : ℝ => t) (by fun_prop)]
    simp [iteratedDeriv_fun_id_zero]
  have hf3 : iteratedDeriv 3 f 0 = 0 := by
    unfold f
    rw [iteratedDeriv_smul_const (f := fun t : ℝ => t) (by fun_prop)]
    simp [iteratedDeriv_fun_id_zero]
  have hx' : ContDiffAt ℝ 3 X (y 0) := by rwa [h0]
  have hx'' : ContDiffAt ℝ 3 X (f 0) := by rwa [hf0]
  have hc := hx'.comp 0 hy
  have hc' : HasDerivAt (X ∘ y) 0 0 := by
    have h := (hx'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (hy.differentiableAt (by norm_num)).hasDerivAt
    rw [h0, hd, zero_apply] at h
    exact h
  have hy' : deriv y 0 = z := by
    have h := (hf'.add (hc'.const_smul (1/2 : ℝ))).congr_of_eventuallyEq he
    simpa using h.deriv
  refine ⟨by simpa using! (hf'.add hc').deriv, ?_⟩
  have hline : X ∘ f = fun t : ℝ => t^3 • X z := funext hs
  have h2 : iteratedDeriv 2 (X ∘ y) 0 = 0 := by
    have h : iteratedDeriv 2 (X ∘ f) 0 = 0 := by
      rw [hline, iteratedDeriv_smul_const (f := fun t : ℝ => t^3) (by fun_prop)]
      norm_num [Nat.descFactorial]
    rw [iteratedDeriv_vcomp_two (hx''.of_le (by norm_num)) (hf.of_le (by norm_num)),
      hf0, hd, hf'.deriv, zero_apply] at h
    rw [iteratedDeriv_vcomp_two (hx'.of_le (by norm_num)) (hy.of_le (by norm_num)),
      h0, hd, hy', zero_apply]
    exact h
  have hy2 : iteratedDeriv 2 y 0 = 0 := by
    have hc2 : ContDiffAt ℝ 2 (X ∘ y) 0 := hc.of_le (by norm_num)
    have he' : y =ᶠ[𝓝 0] f + (1/2 : ℝ) • (X ∘ y) := he
    have hsm : ContDiffAt ℝ 2 ((1/2 : ℝ) • (X ∘ y)) 0 := hc2.const_smul (1/2 : ℝ)
    rw [he'.iteratedDeriv_eq 2, iteratedDeriv_add (hf.of_le (by norm_num)) hsm,
      iteratedDeriv_const_smul hc2, h2, hf2, smul_zero, add_zero]
  change iteratedDeriv 3 (f + X ∘ y) 0 = _
  rw [iteratedDeriv_add hf hc, hf3, zero_add]
  have h3 : iteratedDeriv 3 (X ∘ y) 0 = iteratedDeriv 3 (X ∘ f) 0 := by
    rw [iteratedDeriv_vcomp_three hx' hy, iteratedDeriv_vcomp_three hx'' hf, h0, hf0,
      hy', hf'.deriv, hy2, hf2, hd, zero_apply, zero_apply]
  rw [h3, hline, iteratedDeriv_smul_const (f := fun t : ℝ => t^3) (by fun_prop)]
  norm_num [Nat.descFactorial]

theorem jet {G : Base → ℝ} {I : Fast} {m : Base → Base}
    (h : ∀ᶠ J in 𝓝 I, QuarticAt G J)
    (hm : AnalyticAt ℝ m (I,0)) (h0 : m (I,0) = (I,0))
    (he : ∀ᶠ x in 𝓝 (I,(0 : Phase 3)), side G (-1/2) (m x) = x) (z : Phase 3) :
    let g := fun t : ℝ => (proj (lift G m (assemble I 0 (t • z.1) (t • z.2)))).2
    deriv g 0 = z ∧ iteratedDeriv 3 g 0 = (6 : ℝ) • cubic G (I,z) := by
  let X := fun v : Phase 3 => cubic G (I,v)
  let f := fun t : ℝ => (I,t • z)
  let y := fun t => (m (f t)).2
  have hf : ContDiffAt ℝ 3 f 0 := by unfold f; fun_prop
  have hf0 : f 0 = (I,0) := by simp [f]
  have hx : ContDiffAt ℝ 3 X 0 :=
    (analytic_cubic (h.self_of_nhds.analytic 0)).contDiffAt.comp
      (f := fun v : Phase 3 => (I,v)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : fderiv ℝ X 0 = 0 := by
    have hh := (flat h).comp (0 : Phase 3)
      ((hasFDerivAt_const (𝕜 := ℝ) I (0 : Phase 3)).prodMk (hasFDerivAt_id _))
    simpa using! hh.fderiv
  have hy : ContDiffAt ℝ 3 y 0 := by
    have ha : AnalyticAt ℝ m (f 0) := by rwa [hf0]
    exact (ha.contDiffAt.comp 0 hf).snd
  have hy0 : y 0 = 0 := by rw [show y 0 = (m (f 0)).2 from rfl, hf0, h0]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), m (f t) = (I,y t) ∧
      y t = t • z + (1/2 : ℝ) • X (y t) := by
    rw [← hf0] at he
    filter_upwards [hf.continuousAt.eventually he] with t ht
    rw [side_eq] at ht
    have hi' := congrArg Prod.fst ht
    have hi : m (f t) = (I,y t) := Prod.ext hi' rfl
    refine ⟨hi, ?_⟩
    have hv := congrArg Prod.snd ht
    rw [hi] at hv
    change y t + (-1/2 : ℝ) • X (y t) = t • z at hv
    rw [← hv]
    module
  have hc := curve z hx hd (h.self_of_nhds.cubic_scale z) hy hy0 (hev.mono fun _ ht => ht.2)
  have hg : (fun t : ℝ => (proj (lift G m (assemble I 0 (t • z.1) (t • z.2)))).2)
      =ᶠ[𝓝 0] fun t : ℝ => t • z + X (y t) := by
    filter_upwards [hev] with t ht
    rw [lift, map_add, project_assemble]
    change t • z + (proj (field G (m (f t)))).2 = _
    rw [ht.1]
    rfl
  dsimp only
  rw [hg.deriv_eq, hg.iteratedDeriv_eq 3]
  exact hc

end SpatialKAM.RPS.Midpoint
