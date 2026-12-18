module

public import SpatialKAM.InclinationJet
public import SpatialKAM.PlanarLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A sufficient separated-axis test requiring only the inclination
coefficients. The planar limits use the pinned asymptotic theorem. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Gram
open KAM.Planetary Set Filter
open scoped Topology

def lastColumn (d : Tilt) : Slow :=
  ![4*d 0 + 2*d 3, 4*d 1 + 2*d 4, 8*d 6]

structure Limits (d : Fast → Tilt) : Prop where
  inner : Tendsto (fun t => lastColumn (d (path t)) 0 / t^2) (𝓝[>] 0) (𝓝 3)
  outer : Tendsto (fun t => lastColumn (d (path t)) 1 / t^3) (𝓝[>] 0) (𝓝 (9/4))
  vertical : Tendsto (fun t => lastColumn (d (path t)) 2 / t^2) (𝓝[>] 0) (𝓝 (-3/4))

private def det (a b c e f g : ℝ) :=
  a * c * g - a * f^2 - b^2 * g + 2*b*e*f - c * e^2

private theorem scaled (t : ℝ) (ht : 0 < t) (c : Planar) (d : Tilt) :
    let B := matrix c d
    B.det / t^8 = det (B 0 0 / t^2) (B 0 1 / t^3) (B 1 1 / t^4)
      (lastColumn d 0 / t^2) (lastColumn d 1 / t^3) (lastColumn d 2 / t^2) := by
  intro B
  have h (i : Fin 3) : lastColumn d i = B i 2 := by fin_cases i <;> rfl
  have hs (i j : Fin 3) : B j i = B i j := congrFun (congrFun (symmetric c d) i) j
  unfold det
  rw [h, h, h, Matrix.det_fin_three, hs 1 2, hs 0 2, hs 0 1]
  field_simp
  ring

variable {d : Fast → Tilt}

theorem Limits.determinant (h : Limits d) :
    Tendsto (fun t => (matrix (planar (path t)) (d (path t))).det / t^8)
      (𝓝[>] 0) (𝓝 (-27/16)) := by
  obtain ⟨ha,hb,hc⟩ := planar_limits (d ∘ path)
  have he := h.inner
  have hf := h.outer
  have hg := h.vertical
  have hl := ((((((ha.mul hc).mul hg).sub (ha.mul (hf.pow 2))).sub
    ((hb.pow 2).mul hg)).add (((hb.const_mul 2).mul he).mul hf)).sub (hc.mul (he.pow 2)))
  norm_num at hl ⊢
  refine hl.congr' ?_
  filter_upwards [small] with t ht
  exact (scaled t ht.1 _ _).symm

theorem Limits.nonzero (h : Limits d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (matrix (planar (path t)) (d (path t))).det ≠ 0 := by
  filter_upwards [h.determinant.eventually_ne (by norm_num : (-27/16 : ℝ) ≠ 0)] with t ht
  exact fun he => ht (by rw [he, zero_div])

theorem Limits.realization (h : Limits d)
    (ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, AnalyticAt ℝ (fun J => d J i) (path t))
    (hex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ I in 𝓝 (path t), ∀ z,
      iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2 = inclination (d I) z) :
    Nonempty InclinationJet := by
  obtain ⟨t,ht,hd,h₁,h₂⟩ := (small.and (h.nonzero.and (ha.and hex))).exists
  exact ⟨⟨path t, ht.1, ht.2.1, d, h₁, h₂, hd⟩⟩

end SpatialKAM.RPS.Gram
