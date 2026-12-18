module

public import SpatialKAM.QuarticStep
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! A scalar generator independent of the two longitudes. The midpoint
equation is solved in eight variables, but its displacement is the full
ten-dimensional Hamiltonian vector, including the longitude shift. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Midpoint
open KAM.Planetary KAM
open scoped Topology

abbrev Base := Fast × Phase 3

def proj : Active →L[ℝ] Base :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z => (fast z.2, slow z.2, slow z.1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem project_assemble (I t : Fast) (p q : Slow) : proj (assemble I t p q) = (I,p,q) :=
  Prod.ext (funext (Fin.append_left I p))
    (Prod.ext (funext (Fin.append_right I p)) (funext (Fin.append_right t q)))

def sharp : (Base →L[ℝ] ℝ) →L[ℝ] Active :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun L => linearField (L.comp proj)
      map_add' := by intros; ext i <;> simp [linearField]; exact add_comm _ _
      map_smul' := by intros; ext i <;> simp [linearField] }

theorem form (L : Base →L[ℝ] ℝ) (v : Active) :
    symplecticForm v (sharp L) = L (proj v) := symplecticForm_linearField (L.comp proj) v

theorem fixed (L : Base →L[ℝ] ℝ) : (proj (sharp L)).1 = 0 := by
  funext i
  have h : proj (Pi.single (Fin.castAdd 3 i) 1, 0) = 0 := by
    ext j <;> fin_cases j <;> fin_cases i <;> rfl
  change -L (proj (Pi.single (Fin.castAdd 3 i) 1, 0)) = 0
  rw [h, map_zero, neg_zero]

variable (G : Base → ℝ)

def field (x : Base) := sharp (fderiv ℝ G x)
def cubic (x : Base) := (proj (field G x)).2
def side (a : ℝ) (x : Base) : Base := x + a • proj (field G x)
def turn (x : Base) : Base := (0, -x.2.2, x.2.1)
def lift (m : Base → Base) (z : Active) := z + field G (m (proj z))

theorem side_eq (a : ℝ) (x : Base) : side G a x = (x.1, x.2 + a • cubic G x) := by
  refine Prod.ext ?_ rfl
  simp [side, field, fixed]

theorem analytic_field {x : Base} (h : AnalyticAt ℝ G x) : AnalyticAt ℝ (field G) x :=
  (sharp.analyticAt _).comp h.fderiv

theorem analytic_lift {m : Base → Base} {z : Active} (hm : AnalyticAt ℝ m (proj z))
    (hg : AnalyticAt ℝ G (m (proj z))) : AnalyticAt ℝ (lift G m) z :=
  analyticAt_id.add ((analytic_field G hg).comp (f := m ∘ proj) (hm.comp (proj.analyticAt z)))

theorem actions (m : Base → Base) (z : Active) : (proj (lift G m z)).1 = (proj z).1 := by
  simp [lift, field, fixed]

theorem output {m : Base → Base} {z : Active}
    (hm : side G (-1/2) (m (proj z)) = proj z) :
    proj (lift G m z) = side G (1/2) (m (proj z)) := by
  rw [lift, map_add]
  conv => lhs; lhs; rw [← hm]
  unfold side
  module

private theorem deficit_eq (z : Active) :
    deficit z 0 = ∑ j, oscillatorAction (proj z).2.1 (proj z).2.2 j := by
  simp [deficit]; rfl

private theorem balance (x : Base) (L : Base →L[ℝ] ℝ) :
    L (turn x) = -∑ j, (x.2.1 j * (proj (sharp L)).2.1 j +
      x.2.2 j * (proj (sharp L)).2.2 j) := by
  let v := assemble (0 : Fast) (0 : Fast) (-x.2.2) x.2.1
  have ht : proj v = turn x := project_assemble _ _ _ _
  rw [← ht, ← form]
  unfold symplecticForm
  rw [Fin.sum_univ_add]
  simp only [v, assemble, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
    sub_zero, Finset.sum_const_zero, zero_add, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -x.2.2 i * (sharp L).1 (Fin.natAdd 2 i) - x.2.1 i * (sharp L).2 (Fin.natAdd 2 i) =
    -(x.2.1 i * (sharp L).2 (Fin.natAdd 2 i) + x.2.2 i * (sharp L).1 (Fin.natAdd 2 i))
  ring

theorem moment {m : Base → Base} {z : Active}
    (hm : side G (-1/2) (m (proj z)) = proj z)
    (ht : fderiv ℝ G (m (proj z)) (turn (m (proj z))) = 0) :
    deficit (lift G m z) 0 = deficit z 0 := by
  rw [deficit_eq, deficit_eq, output G hm]
  conv => rhs; rw [← hm]
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← ht, balance, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [side, oscillatorAction, field, Prod.snd_add, Prod.fst_add, Pi.add_apply,
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

private theorem midpoint_form (u v a b : Active) :
    symplecticForm (u + a) (v + b) - symplecticForm u v =
      symplecticForm (u + (1/2 : ℝ) • a) b - symplecticForm (v + (1/2 : ℝ) • b) a := by
  simp only [symplecticForm, ← Finset.sum_sub_distrib, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem canonical {m : Base → Base} {z : Active} (hm : AnalyticAt ℝ m (proj z))
    (hg : AnalyticAt ℝ G (m (proj z)))
    (he : ∀ᶠ x in 𝓝 (proj z), side G (-1/2) (m x) = x) (u v : Active) :
    symplecticForm (fderiv ℝ (lift G m) z u) (fderiv ℝ (lift G m) z v) =
      1 * symplecticForm u v := by
  let D := (fderiv ℝ m (proj z)).comp proj
  let H := fderiv ℝ (fderiv ℝ G) (m (proj z))
  let A := sharp.comp (H.comp D)
  have hD : HasFDerivAt (m ∘ proj) D z :=
    hm.differentiableAt.hasFDerivAt.comp z proj.hasFDerivAt
  have hA : HasFDerivAt (fun y => field G (m (proj y))) A z :=
    sharp.hasFDerivAt.comp z (hg.fderiv.differentiableAt.hasFDerivAt.comp z hD)
  have hL : HasFDerivAt (lift G m) (ContinuousLinearMap.id ℝ Active + A) z :=
    (hasFDerivAt_id z).add hA
  have hM : ∀ w, proj (w + (1/2 : ℝ) • A w) = D w := by
    have hd := hD.add ((proj.hasFDerivAt.comp z hA).const_smul (-1/2 : ℝ))
    have he' : (m ∘ proj + (-1/2 : ℝ) • (proj ∘ fun y => field G (m (proj y)))) =ᶠ[𝓝 z] proj :=
      (proj.continuous.continuousAt.eventually he)
    have hh := (hd.congr_of_eventuallyEq he'.symm).unique proj.hasFDerivAt
    intro w
    have hw := DFunLike.congr_fun hh w
    change D w + (-1/2 : ℝ) • proj (A w) = proj w at hw
    rw [map_add, map_smul, ← hw]
    module
  rw [one_mul, hL.fderiv, add_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, ← sub_eq_zero, midpoint_form]
  change symplecticForm _ (sharp (H (D v))) - symplecticForm _ (sharp (H (D u))) = 0
  rw [form, form, hM, hM, sub_eq_zero]
  exact hg.contDiffAt.isSymmSndFDerivAt_of_omega _ _

end SpatialKAM.RPS.Midpoint
