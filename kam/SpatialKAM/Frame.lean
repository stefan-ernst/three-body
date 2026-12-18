module

public import SpatialKAM.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! CP (7.20)–(7.24) for two planets. Extend the *lifted* horizontal
frame, including its longitude shift, by the identity on the mutual
inclination coordinates. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set

namespace Frame

abbrev Horizontal := Phase (2 + 2)

def core : Active →L[ℝ] Horizontal :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z => (fun i => z.1 i.castSucc, fun i => z.2 i.castSucc)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def node : Active →L[ℝ] Node :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z => (z.1 4, z.2 4)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def join : Horizontal × Node →L[ℝ] Active :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z => (Fin.snoc z.1.1 z.2.1, Fin.snoc z.1.2 z.2.2)
      map_add' := by intros; ext i <;> fin_cases i <;> rfl
      map_smul' := by intros; ext i <;> fin_cases i <;> rfl }

theorem join_core (z : Active) : join (core z, node z) = z := by
  ext i <;> fin_cases i <;> rfl

theorem core_join (x : Horizontal) (y : Node) : core (join (x, y)) = x := by
  ext i <;> fin_cases i <;> rfl

theorem node_join (x : Horizontal) (y : Node) : node (join (x, y)) = y := rfl

theorem form (x y : Horizontal × Node) :
    KAM.symplecticForm (join x) (join y) =
      KAM.symplecticForm x.1 y.1 + (x.2.2 * y.2.1 - x.2.1 * y.2.2) := by
  unfold KAM.symplecticForm
  rw [Fin.sum_univ_castSucc]
  change KAM.symplecticForm (core (join x)) (core (join y)) + _ = _
  rw [core_join, core_join]
  rfl

def lift (z : Active) := join (p11cRotationLift unitPlanets (core z), node z)

def domain := SecularSpectrum.liftDomain (p11cFrameActionDomain unitPlanets)

theorem analytic {z : Active} (hz : core z ∈ domain) : AnalyticAt ℝ lift z :=
  (join.analyticAt _).comp (((p11c_rotationLift_chart _ unit_valid).1.1 _ hz
    |>.comp (core.analyticAt z)).prod (node.analyticAt z))

theorem injective {x y : Active} (hx : core x ∈ domain) (hy : core y ∈ domain)
    (he : lift x = lift y) : x = y := by
  have hc := congrArg core he
  have hn := congrArg node he
  simp only [lift, core_join] at hc
  simp only [lift, node_join] at hn
  have hh := (p11c_rotationLift_chart _ unit_valid).2.1 hx hy hc
  exact (join_core x).symm.trans (by rw [hh, hn, join_core])

theorem canonical {z : Active} (hz : core z ∈ domain) (v w : Active) :
    KAM.symplecticForm (fderiv ℝ lift z v) (fderiv ℝ lift z w) = 1 * KAM.symplecticForm v w := by
  have h := (p11c_rotationLift_chart _ unit_valid).1
  have hd : HasFDerivAt lift (join.comp
      (((fderiv ℝ (p11cRotationLift unitPlanets) (core z)).comp core).prod node)) z :=
    join.hasFDerivAt.comp z (((h.1 _ hz).differentiableAt.hasFDerivAt.comp z
      core.hasFDerivAt).prodMk node.hasFDerivAt)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, form,
    h.2 (core z) hz, one_mul]
  simpa only [join_core] using (form (core v, node v) (core w, node w)).symm

theorem actions (z : Active) : fast (b := 3) (lift z).2 = fast (b := 3) z.2 := by
  funext i
  fin_cases i <;> rfl

def firstTwo (v : Slow) : Fast := fun i => v i.castSucc

def extend (v : Fast) (a : ℝ) : Slow := ![v 0, v 1, a]

def rotate (I : Fast) (v : Slow) : Slow :=
  extend ((p11cFrame unitPlanets (unitPlanets.axes I)).mulVec (firstTwo v)) (v 2)

theorem slow_lift (z : Active) :
    slow (a := 2) (lift z).2 = rotate (fast (b := 3) z.2) (slow (a := 2) z.2) ∧
    slow (a := 2) (lift z).1 = rotate (fast (b := 3) z.2) (slow (a := 2) z.1) := by
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem rotate_sq {I : Fast} (hI : I ∈ p11cFrameActionDomain unitPlanets) (v : Slow) :
    ∑ j, (rotate I v j)^2 = ∑ j, (v j)^2 := by
  let U := p11cFrame unitPlanets (unitPlanets.axes I)
  have hU : U.transpose * U = 1 := (p11c_frameFamily_isSO _ unit_valid I hI).1
  have h : U.mulVec (firstTwo v) ⬝ᵥ U.mulVec (firstTwo v) = firstTwo v ⬝ᵥ firstTwo v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hU, Matrix.one_mulVec]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact congrArg (· + (v 2)^2) (by simpa only [dotProduct, Fin.sum_univ_two, pow_two] using! h)

theorem moment {z : Active} (hz : core z ∈ domain) : deficit (lift z) 0 = deficit z 0 := by
  have hI : fast (b := 3) z.2 ∈ p11cFrameActionDomain unitPlanets := hz
  simp only [deficit, oscillatorAction, (slow_lift z).1, (slow_lift z).2,
    ← Finset.sum_div, Finset.sum_add_distrib, rotate_sq hI]

end Frame

namespace Window
open SpatialKAM.RPS.Frame
variable {l u : Fast} {R : ℝ} (W : Window l u R)
include W

theorem frame_mem {r : ℝ} {z : Active} (hz : z ∈ closure (tube (box l u) r)) :
    core z ∈ Frame.domain := by
  have hb := (Window.bounds hz).1
  exact W.frame_domain (I := fast (b := 3) z.2) ⟨fun i => (hb i).1, fun i => (hb i).2⟩

theorem frame_into : MapsTo Frame.lift (tube (box l u) (R / 2)) (tube (box l u) R) := by
  intro z hz
  refine ⟨by rw [Frame.actions]; exact hz.1, fun j => ?_⟩
  have hm := Frame.moment (W.frame_mem (subset_closure hz))
  simp only [deficit, Fin.sum_univ_three, oscillatorAction] at hm
  have hn (i : Fin 3) : 0 ≤ slow (a := 2) (Frame.lift z).2 i ^ 2 +
      slow (a := 2) (Frame.lift z).1 i ^ 2 := by positivity
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hz.2 0, hz.2 1, hz.2 2, hn 0, hn 1, hn 2, sq_nonneg R]

/-- First canonical step on every separated window. -/
def frame : Change where
  l := l
  u := u
  R := R
  window := W
  r := R / 2
  pos := half_pos W.radius
  le := half_le_self W.radius.le
  ψ := Frame.lift
  analytic := fun _ hz => Frame.analytic (W.frame_mem hz)
  into := W.frame_into.closure_of_continuousOn fun _ hz =>
    (Frame.analytic (W.frame_mem hz)).continuousAt.continuousWithinAt
  injective := fun _ hx _ hy => Frame.injective (W.frame_mem (subset_closure hx))
    (W.frame_mem (subset_closure hy))
  canonical := fun _ hz => Frame.canonical (W.frame_mem (subset_closure hz))
  actions := fun z _ => Frame.actions z
  moment := fun _ hz => Frame.moment (W.frame_mem (subset_closure hz))

theorem frame_slow (I : Fast) (p q : Slow) :
    W.frame.slowImage I p q = (rotate I p, rotate I q) := by
  have hs (a : Fast) (b : Slow) : slow (a := 2) (Fin.append a b) = b :=
    funext (Fin.append_right a b)
  have hf : fast (b := 3) (Fin.append I p) = I := funext (Fin.append_left I p)
  simp only [Change.slowImage, frame, (slow_lift _).1, (slow_lift _).2, assemble, hs, hf]

end Window
end SpatialKAM.RPS
