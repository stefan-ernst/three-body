module

public import SpatialKAM.VerticalLimit
public import SpatialKAM.QuarticStep
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. The spatial determinant at hierarchical unit actions.
The two mixed entries are the only asymptotic inputs. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Inclination
open KAM.Planetary Filter Topology Set

def matrix (m : Fast → Fast) (I : Fast) : Torsion :=
  let H := p11cBeta unitPlanets (unitPlanets.axes I)
  !![H 0 0, H 0 1, m I 0; H 0 1, H 1 1, m I 1; m I 0, m I 1, Ray.vertical I]

theorem symmetric (m : Fast → Fast) (I : Fast) : (matrix m I).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def limitEntry (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :=
  Tendsto (fun r => f r / r^n) (𝓝[>] 0) (𝓝 c)

theorem from_relative {f g : ℝ → ℝ} {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h : p11cRelativeError f g) (e : ∀ r : ℝ, 0 < r → g (r^2) = c * r^n) :
    limitEntry (fun r => f (r^2)) n c := by
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 (0^2)) from
      (by fun_prop : Continuous fun r : ℝ => r^2).continuousWithinAt)
  have hs : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,eventually_mem_nhdsWithin.mono fun r hr =>
      pow_pos (show 0 < r from hr) 2⟩
  unfold p11cRelativeError at h
  have ht' := (((h.trans_tendsto ht).comp hs).add_const 1).mul_const c
  simp only [Function.comp_def,sub_add_cancel,zero_add,one_mul] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [e r hr']
  field_simp

def plane (r : ℝ) := p11cBeta unitPlanets ![r^2,1]

theorem planar_limits :
    limitEntry (fun r => plane r 0 0) 2 (3/4) ∧
    limitEntry (fun r => plane r 0 1) 3 (-9/4) ∧
    limitEntry (fun r => plane r 1 1) 4 (-3) := by
  obtain ⟨a,b,c,_⟩ := asymptotics unitPlanets unit_valid
  refine ⟨from_relative (by norm_num) a ?_,from_relative (by norm_num) b ?_,
    from_relative (by norm_num) c ?_⟩
  · intro r _; simp [unitPlanets]
  · intro r hr
    rw [p11cAe_rpow_three_half (pow_pos hr _),Real.sqrt_sq hr.le]
    simp [unitPlanets]; ring
  · intro r _
    simp [unitPlanets]; ring

def cubic (a b c d e f : ℝ) := a*d*f + 2*b*c*e - a*e^2 - d*c^2 - f*b^2

theorem det_scaled (m : Fast → Fast) {r : ℝ} (hr : 0 < r) :
    (matrix m ![r,1]).det / r^8 =
      cubic (plane r 0 0 / r^2) (plane r 0 1 / r^3) (m ![r,1] 0 / r^2)
        (plane r 1 1 / r^4) (m ![r,1] 1 / r^3) (Ray.vertical ![r,1] / r^2) := by
  have eq : unitPlanets.axes ![r,1] = ![r^2,1] := by
    funext i; fin_cases i <;> simp [PlanarData.axes,PlanarData.kappa,unitPlanets]
  rw [Matrix.det_fin_three]
  simp [matrix,eq,plane,cubic]
  field_simp
  ring

def Limits (m : Fast → Fast) :=
  limitEntry (fun r => m ![r,1] 0) 2 3 ∧ limitEntry (fun r => m ![r,1] 1) 3 (9/4)

theorem determinant {m : Fast → Fast} (hm : Limits m) :
    limitEntry (fun r => (matrix m ![r,1]).det) 8 (-27/16) := by
  obtain ⟨a,b,d⟩ := planar_limits
  obtain ⟨c,e⟩ := hm
  unfold limitEntry at a b c d e
  have f := Ray.vertical_limit
  have h := (((((a.mul d).mul f).add
    ((((tendsto_const_nhds (x := (2:ℝ))).mul b).mul c).mul e)).sub
    (a.mul (e.pow 2))).sub (d.mul (c.pow 2))).sub (f.mul (b.pow 2))
  norm_num at h ⊢
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ hr => (det_scaled m hr).symm)

theorem separated {m : Fast → Fast} (hm : Limits m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 4*r < 1 ∧ (matrix m ![r,1]).det ≠ 0 := by
  have h := determinant hm
  unfold limitEntry at h
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4)),h.eventually (gt_mem_nhds (by norm_num : (-27/16:ℝ) < 0))]
    with r hr hl hn
  refine ⟨hr,by linarith [show r < 1/4 from hl],fun he => ?_⟩
  simp [he] at hn

end SpatialKAM.RPS.Inclination
