module

public import SpatialKAM.ProjectedJet
public import SpatialKAM.FifthMode
public import SpatialKAM.SpatialJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. Separate the pure vertical torsion entry and
reduce all remaining inclination terms to a planar Hessian. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Ray
open KAM.Planetary Set Real

def firstMode (I : Fast) :=
  I 0^2 * I 1^2 * ((I 1^2)^3)⁻¹ * SecularForm.laplaceDef (3/2) 1 (I 0^2 / I 1^2)

/-- The coefficient of the square of the inclination action is half this entry. -/
def vertical (I : Fast) :=
  -firstMode I / (2 * I 0 * I 1) -
    3 * (scale I * (I 0^2 * I 1^2))^2 * fifthMode (I 0^2) (I 1^2)

def mixed (I : Fast) (z : Phase 3) :=
  scale I * (iteratedDeriv 2 (projectedMean I z) 0 / 2) +
    (action (z.2 0,z.1 0) / (2 * I 0^2) + action (z.2 1,z.1 1) / (2 * I 1^2)) *
      firstMode I * action (pole z)

def squareKernel (I : Fast) (z : Phase 3) (t : Fast) :=
  (projections I z 0 t)^2 * ((√(base I z 0 t))^5)⁻¹

variable {I : Fast} (hi : ∀ i, 0 < I i) (hab : I 0^2 < I 1^2)
include hi

private theorem circle_pos (z : Phase 3) (t : Fast) (i : Fin 2) :
    pos I z i 0 t = I i ^ 2 • SecularForm.cvec (t i) := by
  simp only [pos, ellipse, zero_smul, Pi.zero_apply, SecularForm.poincare_circle_fst
    one_pos one_pos (hi i), one_pow, one_mul, div_one]
  rfl

private theorem circle_dist (z : Phase 3) (t : Fast) :
    √(base I z 0 t) = √(SecularForm.sep2 (I 0^2) (I 1^2) (t 0 - t 1)) := by
  unfold base
  rw [circle_pos hi,circle_pos hi]
  exact SecularForm.planeLength_circ _ _ _ _

private theorem circles (z : Phase 3) (t : Fast) :
    planarKernel I z 0 t = (I 0^2 * I 1^2) *
      circleKernel (I 0^2) (I 1^2) (pole z) (t 0) (t 1) ∧
    squareKernel I z t = (I 0^2 * I 1^2)^2 *
      fifthKernel (I 0^2) (I 1^2) (pole z) (t 0) (t 1) := by
  have hp : projections I z 0 t = (I 0^2 * I 1^2) *
      (project (pole z) (SecularForm.cvec (t 0)) * project (pole z) (SecularForm.cvec (t 1))) := by
    simp only [projections,circle_pos hi,project,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [planarKernel,squareKernel,circle_dist hi,hp,circleKernel,fifthKernel,div_eq_mul_inv]
  constructor <;> ring

include hab

theorem square_average (z : Phase 3) :
    SecularForm.avg (squareKernel I z) =
      (I 0^2 * I 1^2)^2 * (action (pole z)^2 * fifthMode (I 0^2) (I 1^2)) := by
  rw [funext (fun t => (circles hi z t).2),SecularForm.avg_const_mul,
    fifth_average (pow_pos (hi 0) _) hab]

theorem projected_zero (z : Phase 3) :
    projectedMean I z 0 = firstMode I * action (pole z) := by
  rw [projectedMean,funext (fun t => (circles hi z t).1),SecularForm.avg_const_mul,
    circle_average (pow_pos (hi 0) _) hab, firstMode]
  ring

private theorem extra_zero (z : Phase 3) (t : Fast) :
    extra I z 0 t = drift I z 0 * planarKernel I z 0 t +
      (-(3/2) * scale I ^ 2) * squareKernel I z t := by
  have hd : 0 < √(base I z 0 t) := by
    rw [circle_dist hi]
    exact sqrt_pos.mpr (SecularForm.sep2_pos (pow_pos (hi 0) _) hab _)
  have he : weight I z 0 t = scale I * projections I z 0 t := by
    have hs (i) : orbitalSpin I 0 0 i = I i := by simp [orbitalSpin,action,sq]
    simp only [weight,zero_smul,hs,scale]
  simp only [extra,tilted,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,
    he,squareKernel,← two_mul]
  field_simp
  ring

omit hi hab in
theorem spatial_correction {l u : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ box l u)
    (z : Phase 3) : iteratedDeriv 2 (coeff I z) 0 / 2 =
      mixed I z + vertical I * action (pole z)^2 / 2 := by
  have hi (i) := (W.positive i).trans (hI i trivial).1
  have hc : I ∈ Icc l u := ⟨fun i => (hI i trivial).1.le, fun i => (hI i trivial).2.le⟩
  have hab : I 0^2 < I 1^2 := by
    have ha : unitPlanets.axes I ∈ p11cAxes := W.frame_domain hc
    simpa [PlanarData.axes,PlanarData.kappa,unitPlanets] using ha.2
  have hz : (0 : ℝ) • z ∈ discs R := by
    rw [zero_smul]; exact mem_of_mem_nhds (discs_nhds W.radius)
  have hk : Continuous (planarKernel I z 0) := continuous_iff_continuousAt.mpr fun t =>
    (smooth_kernels W hI hz t).1.continuousAt.comp (f := fun t => (0,t))
      (continuousAt_const.prodMk continuousAt_id)
  have hs : Continuous (squareKernel I z) := by
    rw [funext (fun t => (circles hi z t).2)]
    exact continuous_const.mul ((fifth_continuous (pow_pos (hi 0) _) hab (pole z)).comp
      (f := fun t : Fast => (t 0,t 1)) ((continuous_apply 0).prodMk (continuous_apply 1)))
  have hp : SecularForm.avg (planarKernel I z 0) = _ := projected_zero hi hab z
  rw [inclination_jet W hI,funext (extra_zero hi hab z),
    SecularForm.avg_add (f := fun t => drift I z 0 * planarKernel I z 0 t)
      (g := fun t => (-(3/2) * scale I ^ 2) * squareKernel I z t)
      ((continuous_const.mul hk).continuousOn.integrableOn_compact SecularForm.isCompact_cell)
      (continuous_const.mul hs),SecularForm.avg_const_mul,SecularForm.avg_const_mul,hp,
    square_average hi hab, mixed, vertical]
  have e (i) : orbitalSpin I 0 0 i = I i := by simp [orbitalSpin,action,sq]
  simp only [drift,zero_smul,e]
  ring

end SpatialKAM.RPS.Ray
