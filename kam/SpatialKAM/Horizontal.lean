module

public import SpatialKAM.Frame

/-! Horizontal restriction of the *spatial* average after the first
canonical change. Planar phases here are `(position, momentum)`, while
the arguments of `normalizedPotential` have momentum first. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set SpatialKAM.RPS.Frame

theorem potential_horizontal (I t : Fast) (z : Phase 2) :
    potential I (extend z.2 0) (extend z.1 0) t =
      p11cHatFix unitPlanets (assemble I t z.2 z.1) := by
  have hx (i : Fin 2) : bodyVector
      (poincareProd unitPlanets.m unitPlanets.kappa (assemble I t z.2 z.1)).1 i =
      (ellipse I (extend z.2 0) (extend z.1 0) i (t i)).1 := by
    funext j
    simp only [bodyVector, poincareProd, Equiv.symm_apply_apply, unitPlanets,
      PlanarData.kappa, one_mul, planetBlock_assemble]
    fin_cases i <;> rfl
  unfold p11cHatFix Function.comp fFix
  rw [qe_pairPotential_two, hx, hx]
  simp only [potential, radicand, distanceSq, correction, project,
    show ∀ a : Fast, extend a 0 2 = 0 from fun _ => rfl, zero_mul, add_zero, mul_zero,
    planeLength, neg_div]
  simp [unitPlanets]

theorem mean_horizontal (I : Fast) (z : Phase 2) :
    potentialMean I (extend z.2 0) (extend z.1 0) =
      p11cSecular (p11cHatFix unitPlanets) I z := by
  unfold potentialMean
  rw [show potential I (extend z.2 0) (extend z.1 0) = _ from
    funext fun t => potential_horizontal I t z]
  rfl

namespace Window
variable {l u : Fast} {R : ℝ} (W : Window l u R)
include W

theorem frame_horizontal (I : Fast) (z : Phase 2) :
    W.frame.normalizedPotential I (extend z.2 0) (extend z.1 0) = p11cBK unitPlanets I z := by
  rw [Change.normalizedPotential, W.frame_slow]
  have h (v : Fast) : rotate I (extend v 0) =
      extend ((p11cFrame unitPlanets (unitPlanets.axes I)).mulVec v) 0 := by
    have e : firstTwo (extend v 0) = v := by funext i; fin_cases i <;> rfl
    rw [rotate, e]
    rfl
  simp only [h]
  exact mean_horizontal I (p11cRotateSlow (p11cFrame unitPlanets (unitPlanets.axes I)) z)

/-- All derivatives through order five of the horizontal residual vanish.
The quartic here is the rotated polynomial, before Birkhoff normalization. -/
theorem horizontal_jet {I : Fast} (hI : I ∈ Icc l u) :
    p11cJetEq 5 (fun z : Phase 2 =>
      W.frame.normalizedPotential I (extend z.2 0) (extend z.1 0) -
      W.frame.normalizedPotential I 0 0 -
      (∑ j : Fin 2, frequencies I j.castSucc * oscillatorAction z.2 z.1 j) -
      p11cQuartic (p11cCoeffs unitPlanets (unitPlanets.axes I))
        (p11cRotateSlow (p11cFrame unitPlanets (unitPlanets.axes I)) z)) 0 := by
  have h0 : W.frame.normalizedPotential I 0 0 = p11cBC unitPlanets I := by
    have he : extend 0 0 = 0 := by funext i; fin_cases i <;> rfl
    simpa only [Prod.fst_zero, Prod.snd_zero, he, p11cBK, p11cB_rotate_zero, p11cBC] using
      W.frame_horizontal I 0
  have hf (j : Fin 2) : frequencies I j.castSucc = p11cBFreq unitPlanets I j := by
    fin_cases j <;> rfl
  simp only [W.frame_horizontal, h0, hf]
  exact p11cB_R_jetEq _ unit_valid (W.frame_domain hI)
    (fun i => (W.positive i).trans_le (hI.1 i))

end Window
end SpatialKAM.RPS
