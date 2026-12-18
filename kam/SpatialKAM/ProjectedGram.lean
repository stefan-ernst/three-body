module

public import SpatialKAM.ProjectedSymmetry
public import SpatialKAM.SpatialLimit
public import SpatialKAM.VerticalLimit
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. The seven inclination coefficients in the canonical
eigenframe, obtained by polarization of two planar quadratic forms. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Projected
open KAM.Planetary Modes Gram Set Filter Topology

def pack (b : Bool) (v : Fast) : Args := if b then (v,0,0) else (0,0,v)

def Q (I : Fast) (b : Bool) (v : Fast) :=
  Ray.scale I * (Hessian I axis (pack b v) (pack b v) / 2) +
    (v 0 ^ 2 / (8 * I 0 ^ 2) + v 1 ^ 2 / (8 * I 1 ^ 2)) * Ray.firstMode I

def col (I : Fast) (i : Fin 2) : Fast := fun j => p11cFrame unitPlanets (unitPlanets.axes I) j i

def entry (I : Fast) (b : Bool) (i : Fin 2) := Q I b (col I i)

def cross (I : Fast) (b : Bool) :=
  Q I b (col I 0 + col I 1) - entry I b 0 - entry I b 1

def tilt (I : Fast) : Tilt :=
  ![entry I false 0, entry I false 1, cross I false,
    entry I true 0 - entry I false 0, entry I true 1 - entry I false 1,
    cross I true - cross I false, Ray.vertical I / 8]

theorem polarize (I : Fast) (b : Bool) (x y : ℝ) :
    Q I b (x • col I 0 + y • col I 1) =
      entry I b 0 * x^2 + entry I b 1 * y^2 + cross I b * x*y := by
  have hp (s t : ℝ) (v w : Fast) :
      pack b (s • v + t • w) = s • pack b v + t • pack b w := by
    cases b <;> simp [pack,Prod.smul_mk]
  have ha (v w : Fast) : pack b (v+w) = pack b v + pack b w := by
    simpa using hp 1 1 v w
  simp only [cross,entry,Q,hp,ha,map_add,map_smul,add_apply,smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mixed_eq {I : Fast} (hi : ∀ i, 0 < I i) (gap : I 0^2 < I 1^2) (z : Phase 3) :
    Ray.mixed I z =
      Q I true (along (Ray.pole z) (Frame.firstTwo z.2) (Frame.firstTwo z.1)) +
      Q I false (across (Ray.pole z) (Frame.firstTwo z.2) (Frame.firstTwo z.1)) := by
  rw [Ray.mixed,projected_hessian hi gap]
  have h := orient hi gap (Ray.pole z) (Frame.firstTwo z.2) (Frame.firstTwo z.1)
  rw [split hi gap] at h
  unfold form at h
  unfold direction
  rw [h]
  simp only [Q,pack,ite_true,Bool.false_eq_true,ite_false,along,across,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Frame.firstTwo,Ray.pole,action,sq,
    show (0 : Fin 2).castSucc = 0 from rfl,show (1 : Fin 2).castSucc = 1 from rfl]
  ring

theorem frame_eq (I : Fast) (z : Phase 3) :
    along (Ray.pole (rotated I z)) (Frame.firstTwo (rotated I z).2)
      (Frame.firstTwo (rotated I z).1) = dot z 0 2 • col I 0 + dot z 1 2 • col I 1 ∧
    across (Ray.pole (rotated I z)) (Frame.firstTwo (rotated I z).2)
      (Frame.firstTwo (rotated I z).1) =
      skew z 2 0 • col I 0 + skew z 2 1 • col I 1 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [rotated,Frame.firstTwo,Frame.rotate,Frame.extend,along,across,Ray.pole,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,col,dot,skew] <;> ring

theorem gram_eq (I : Fast) (z : Phase 3) :
    Q I true (dot z 0 2 • col I 0 + dot z 1 2 • col I 1) +
      Q I false (skew z 2 0 • col I 0 + skew z 2 1 • col I 1) +
      Ray.vertical I * action (Ray.pole (rotated I z))^2 / 2 = inclination (tilt I) z := by
  have e (i : Fin 3) : skew z 2 i ^ 2 = dot z i i * dot z 2 2 - dot z i 2 ^ 2 := by
    unfold skew dot; ring
  have f : skew z 2 0 * skew z 2 1 = dot z 0 1 * dot z 2 2 - dot z 0 2 * dot z 1 2 := by
    unfold skew dot; ring
  have g : action (Ray.pole (rotated I z)) = dot z 2 2 / 2 := by
    change (z.2 2 ^ 2 + z.1 2 ^ 2) / 2 = _
    unfold dot; ring
  rw [polarize,polarize,e,e,mul_assoc (cross I false),f,g]
  simp [tilt,inclination]
  ring

theorem expansion {l u I : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ box l u)
    (z : Phase 3) :
    iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2 = inclination (tilt I) z := by
  have hi (i) := (W.positive i).trans (hI i trivial).1
  have ha : unitPlanets.axes I ∈ p11cAxes :=
    W.frame_domain ⟨fun i => (hI i trivial).1.le,fun i => (hI i trivial).2.le⟩
  have gap : I 0^2 < I 1^2 := by
    simpa [PlanarData.axes,PlanarData.kappa,unitPlanets] using ha.2
  rw [Ray.spatial_correction W hI,mixed_eq hi gap,(frame_eq I z).1,(frame_eq I z).2,gram_eq]

theorem last_eq (I : Fast) (i : Fin 2) :
    lastColumn (tilt I) i.castSucc = 2 * (entry I true i + entry I false i) := by
  fin_cases i <;> simp [lastColumn,tilt] <;> ring

theorem vertical : Tendsto (fun t => lastColumn (tilt (path t)) 2 / t^2)
    (𝓝[>] 0) (𝓝 (-3/4)) := by
  exact Ray.vertical_limit.congr' (Eventually.of_forall fun t => by
    simp [lastColumn,tilt,path]; ring)

end SpatialKAM.RPS.Projected
