module

public import SpatialKAM.MixedFrame
public import SpatialKAM.MixedDiagonal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonsingular spatial torsion and the physical five-torus theorem
for the fixed unit-Kepler chart. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Filter Set MeasureTheory Real
open scoped Topology

namespace Mixed
open Gram

def Q (t : ℝ) (v : Fast) := fderiv ℝ (fderiv ℝ B) (t,0) (0,v) (0,v) / 2

theorem homogeneous (t c : ℝ) (v : Fast) : Q t (c • v) = c^2 * Q t v := by
  have h : ((0 : ℝ), c • v) = c • ((0 : ℝ),v) := by simp
  simp only [Q, h, map_smul, smul_apply, smul_eq_mul]
  ring

theorem limit {v : ℝ → Fast} {w : Fast} (h : Tendsto v (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun t => Q t (v t)) (𝓝[>] 0) (𝓝 (Q 0 w)) := by
  have hz : ContinuousAt (fun z : Param => (z.1,(0 : Fast))) (0,w) :=
    continuousAt_fst.prodMk continuousAt_const
  have hw : ContinuousAt (fun z : Param => ((0 : ℝ),z.2)) (0,w) :=
    continuousAt_const.prodMk continuousAt_snd
  have hc : ContinuousAt (Function.uncurry Q) (0,w) :=
    (((analytic.fderiv.fderiv.continuousAt.comp
      (f := fun z : Param => (z.1,(0 : Fast))) hz).clm_apply hw).clm_apply hw).div_const 2
  exact hc.tendsto.comp (right.prodMk_nhds h)

theorem trace_eq (v : ℝ → Fast) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Axial.trace (path t) (v t) = t^3 * Q t (scaled t (v t)) := by
  have hz : Tendsto (fun t => (t,(0 : Fast))) (𝓝[>] 0) (𝓝 (0 : Param)) :=
    right.prodMk_nhds tendsto_const_nhds
  filter_upwards [Gram.small, hz.eventually analytic.eventually_analyticAt] with t ht hb
  have hs : Axial.separated (path t) := ⟨ht.1, show t < 1 by linarith [ht.1,ht.2.1]⟩
  have ha (w : Axial.W) : ContDiffAt ℝ 2 (fun s : ℝ => Axial.mean (path t, s • w)) 0 :=
    ((Axial.analytic hs).comp_of_eq (f := fun s : ℝ => (path t, s • w))
      (analyticAt_const.prod (analyticAt_id.smul analyticAt_const)) (by simp)).contDiffAt
  have he := (scale ht.1 (by linarith [ht.2.1]) (v t)).iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_add (ha _) (ha _), iteratedDeriv_const_mul_field] at he
  have hq : iteratedDeriv 2 (fun s : ℝ => B (t,s • scaled t (v t))) 0 / 2 =
      Q t (scaled t (v t)) := Axial.second_line hb _
  rw [Axial.trace, ← Axial.line hs, ← Axial.line hs, ← hq]
  linarith

theorem inner_limit :
    Tendsto (fun t => Axial.trace (path t) (Axial.col (path t) 0) / t^2)
      (𝓝[>] 0) (𝓝 3) := by
  have h₀ : Q 0 ![1,0] = 3 := by
    rw [show Q 0 ![1,0] = _ from (Axial.second_line (a := (0 : ℝ)) analytic
      (![1,0] : Fast)).symm]
    have he (s : ℝ) : s • (![1,0] : Fast) = ![s,0] := by ext i; fin_cases i <;> simp
    simp_rw [he]
    exact inner
  have h := limit inner_frame
  have he : (![-1,0] : Fast) = (-1 : ℝ) • (![1,0] : Fast) := by ext i; fin_cases i <;> simp
  rw [he, homogeneous, h₀] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Gram.small, trace_eq (fun t => Axial.col (path t) 0)] with t ht hv
  rw [hv, homogeneous, sq_sqrt ht.1.le]
  have := ht.1
  field_simp

theorem outer_limit :
    Tendsto (fun t => Axial.trace (path t) (Axial.col (path t) 1) / t^3)
      (𝓝[>] 0) (𝓝 (9/4)) := by
  have h₀ : Q 0 ![0,1] = 9/4 := by
    rw [show Q 0 ![0,1] = _ from (Axial.second_line (a := (0 : ℝ)) analytic
      (![0,1] : Fast)).symm]
    have he (s : ℝ) : s • (![0,1] : Fast) = ![0,s] := by ext i; fin_cases i <;> simp
    simp_rw [he]
    exact outer
  have h := limit outer_frame
  have he : (![0,-1] : Fast) = (-1 : ℝ) • (![0,1] : Fast) := by ext i; fin_cases i <;> simp
  rw [he, homogeneous, h₀] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Gram.small, trace_eq (fun t => Axial.col (path t) 1)] with t ht hv
  rw [hv]
  have := ht.1
  field_simp

theorem limits : Gram.Limits Axial.coeffs := by
  refine ⟨inner_limit.congr' (Eventually.of_forall fun t => by rw [← Axial.column]; rfl),
    outer_limit.congr' (Eventually.of_forall fun t => by rw [← Axial.column]; rfl),
    Vertical.last ?_⟩
  filter_upwards [Gram.small] with t ht
  exact Axial.expansion (I := path t) ⟨ht.1, show t < 1 by linarith [ht.1,ht.2.1]⟩

theorem determinant :
    Tendsto (fun t => (Gram.matrix (Gram.planar (path t)) (Axial.coeffs (path t))).det / t^8)
      (𝓝[>] 0) (𝓝 (-27/16)) := limits.determinant

end Mixed

theorem inclination_jet : Nonempty InclinationJet := by
  obtain ⟨t,ht,hd⟩ := (Gram.small.and Mixed.limits.nonzero).exists
  exact Axial.realization (I := Gram.path t) ht.1 ht.2.1 hd

theorem quartic_step : Nonempty QuarticStep := by
  obtain ⟨A⟩ := inclination_jet
  exact A.generator.realization

/-- Arbitrarily small positive rational planetary masses with a
positive-volume family of physical spatial five-tori. -/
theorem newtonian_five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S := by
  obtain ⟨N⟩ := quartic_step
  exact N.five_tori hc

end SpatialKAM.RPS
