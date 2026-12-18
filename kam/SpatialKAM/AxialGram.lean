module

public import SpatialKAM.AxialSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The seven analytic coefficients of the Newtonian inclination jet.
Only traces of the two eccentricity blocks enter the mixed torsion. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Axial
open KAM.Planetary KAM.Kepler Real Set Filter
open scoped Topology

variable {I : Fast}

private theorem parallelogram (I : Fast) (v w : W) :
    jet I (v+w) + jet I (v-w) = 2 * (jet I v + jet I w) := by
  have ha : ((0 : Fast),v+w) = ((0 : Fast),v) + (0,w) := by simp [Prod.mk_add_mk]
  have hs : ((0 : Fast),v-w) = ((0 : Fast),v) - (0,w) := by simp [Prod.mk_sub_mk]
  simp only [jet, ha, hs, map_add, map_sub, add_apply, sub_apply]
  ring

theorem split (h : separated I) (p q : Fast) (r : ℝ) :
    jet I (p,q,r) = jet I (p,0,0) + jet I (0,q,0) + jet I (0,0,1) * r^2 := by
  have h₁ := parallelogram I (0,q,0) (p,0,0)
  have h₂ := parallelogram I (p,q,0) (0,0,r)
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, zero_add, add_zero, zero_sub, sub_zero,
    reflected h, reversed h] at h₁ h₂
  have hr : jet I (0,0,r) = jet I (0,0,1) * r^2 := by
    have he : ((0,0,0,r) : X) = r • ((0,0,0,1) : X) := by simp
    simp only [jet, he, map_smul, smul_apply, smul_eq_mul]
    ring
  linarith

def cross (I : Fast) (v w : W) := jet I (v+w) - jet I v - jet I w

theorem binary (I : Fast) (v w : W) (a b : ℝ) :
    jet I (a • v + b • w) = jet I v * a^2 + jet I w * b^2 + cross I v w * a * b := by
  have ha (x y : W) : ((0 : Fast),x+y) = ((0 : Fast),x) + (0,y) := by simp [Prod.mk_add_mk]
  have hs (x : W) (c : ℝ) : ((0 : Fast),c • x) = c • ((0 : Fast),x) := by simp
  simp only [cross, jet, ha, hs, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

def col (I : Fast) (j : Fin 2) : Fast := fun i => p11cFrame unitPlanets (unitPlanets.axes I) i j

def perp (I : Fast) (j : Fin 2) : W := (col I j, 0, 0)
def along (I : Fast) (j : Fin 2) : W := (0, col I j, 0)

def coeffs (I : Fast) : Gram.Tilt :=
  let p := perp I
  let q := along I
  ![jet I (p 0), jet I (p 1), cross I (p 0) (p 1),
    jet I (q 0) - jet I (p 0), jet I (q 1) - jet I (p 1),
    cross I (q 0) (q 1) - cross I (p 0) (p 1), jet I (0,0,1)]

theorem analytic_coeffs (h : separated I) (i : Fin 7) :
    AnalyticAt ℝ (fun J => coeffs J i) I := by
  have ha : unitPlanets.axes I ∈ p11cAxes := by
    simpa [p11cAxes, PlanarData.axes, PlanarData.kappa, unitPlanets] using
      And.intro (sq_pos_of_pos h.1) (pow_lt_pow_left₀ h.2 h.1.le (by decide : 2 ≠ 0))
  have hc (j : Fin 2) : AnalyticAt ℝ (fun J => col J j) I :=
    analyticAt_pi_iff.mpr fun k => (p11c_frame_analyticAt _ unit_valid ha k j).comp
      (p11c_axes_map_analyticAt _ unit_valid I)
  have hp (j : Fin 2) : AnalyticAt ℝ (fun J => perp J j) I := (hc j).prod analyticAt_const
  have hq (j : Fin 2) : AnalyticAt ℝ (fun J => along J j) I :=
    analyticAt_const.prod ((hc j).prod analyticAt_const)
  have hx {v w : Fast → W} (hv : AnalyticAt ℝ v I) (hw : AnalyticAt ℝ w I) :
      AnalyticAt ℝ (fun J => cross J (v J) (w J)) I :=
    ((jet_analytic h (hv.add hw)).sub (jet_analytic h hv)).sub (jet_analytic h hw)
  fin_cases i
  · exact jet_analytic h (hp 0)
  · exact jet_analytic h (hp 1)
  · exact hx (hp 0) (hp 1)
  · exact (jet_analytic h (hq 0)).sub (jet_analytic h (hp 0))
  · exact (jet_analytic h (hq 1)).sub (jet_analytic h (hp 1))
  · exact (hx (hq 0) (hq 1)).sub (hx (hp 0) (hp 1))
  · exact jet_analytic h analyticAt_const

private theorem aligned (I : Fast) (g r : ℝ) (z : Phase 3) :
    let w := align g r (rotated I z)
    let a := fun i => rot g (vector z i) 1
    let b := fun i => rot g (vector z i) 0
    (w.1, (0 : Fast), (0 : ℝ)) = a 0 • perp I 0 + a 1 • perp I 1 ∧
    ((0 : Fast), w.2.1, (0 : ℝ)) = b 0 • along I 0 + b 1 • along I 1 := by
  dsimp only
  constructor
  · apply Prod.ext _ (by simp [perp])
    funext i
    fin_cases i <;> simp [align, vector, rot, rotated, Frame.rotate, Frame.extend, Frame.firstTwo,
      perp, col, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · refine Prod.ext (by simp [along]) (Prod.ext ?_ (by simp [along]))
    funext i
    fin_cases i <;> simp [align, vector, rot, rotated, Frame.rotate, Frame.extend, Frame.firstTwo,
      along, col, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem expansion (h : separated I) (z : Phase 3) :
    iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2 = Gram.inclination (coeffs I) z := by
  obtain ⟨g,r,hg⟩ := exists_axis z
  have hp : rot g (vector (rotated I z) 2) = ![r,0] := hg
  obtain ⟨hv,hw⟩ := aligned I g r z
  rw [reduction h hp]
  have hs := split h (align g r (rotated I z)).1 (align g r (rotated I z)).2.1 r
  rw [hv, hw, binary, binary] at hs
  change jet I (align g r (rotated I z)) = _ at hs
  rw [hs]
  simp [Gram.inclination, dot_rot z g, hg, coeffs]
  ring

def trace (I : Fast) (v : Fast) := 2 * (jet I (v,0,0) + jet I (0,v,0))

theorem column (I : Fast) (i : Fin 2) :
    Gram.lastColumn (coeffs I) i.castSucc = trace I (col I i) := by
  fin_cases i <;> simp [Gram.lastColumn, coeffs, perp, along, trace] <;> ring

theorem nearby (h : separated I) : ∀ᶠ J in 𝓝 I, separated J := by
  exact ((isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) (continuous_apply 1))).mem_nhds h

theorem realization (h : 0 < I 0) (hg : 4 * I 0 < I 1)
    (hd : (Gram.matrix (Gram.planar I) (coeffs I)).det ≠ 0) : Nonempty InclinationJet := by
  have hs : separated I := ⟨h, by linarith⟩
  exact ⟨⟨I, h, hg, coeffs, analytic_coeffs hs, (nearby hs).mono fun _ hj => expansion hj, hd⟩⟩

open MeasureTheory in
theorem five_tori
    (hi : Tendsto (fun t => trace (Gram.path t) (col (Gram.path t) 0) / t^2) (𝓝[>] 0) (𝓝 3))
    (ho : Tendsto (fun t => trace (Gram.path t) (col (Gram.path t) 1) / t^3) (𝓝[>] 0) (𝓝 (9/4)))
    {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, separated (Gram.path t) := by
    filter_upwards [Gram.small] with t ht
    exact ⟨ht.1, show t < 1 by linarith [ht.1,ht.2.1]⟩
  refine five_tori_of_mixed (d := coeffs) (hs.mono fun _ h => analytic_coeffs h)
    (hs.mono fun _ h => (nearby h).mono fun _ hj => expansion hj) ?_ ?_ hc
  · exact hi.congr' (Eventually.of_forall fun t => by rw [← column]; rfl)
  · exact ho.congr' (Eventually.of_forall fun t => by rw [← column]; rfl)

end SpatialKAM.RPS.Axial
