module

public import SpatialKAM.Gram
import Mathlib.Tactic.Linarith

/-! The remaining input concerns only the Newtonian inclination
integral at nearby actions and a determinant at the central action. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Gram Set MeasureTheory
open scoped Topology

structure InclinationJet where
  center : Fast
  positive : 0 < center 0
  gap : 4 * center 0 < center 1
  d : Fast → Tilt
  analytic : ∀ i, AnalyticAt ℝ (fun J => d J i) center
  expansion : ∀ᶠ I in 𝓝 center, ∀ z, iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2 =
    inclination (d I) z
  torsion : (Gram.matrix (Gram.planar center) (d center)).det ≠ 0

namespace InclinationJet
variable (A : InclinationJet)

def coefficients (I : Fast) := amplitudes (Gram.planar I) (A.d I)

theorem decomposition : ∀ᶠ I in 𝓝 A.center, ∀ z, quartic I z =
    actionForm (Gram.matrix (Gram.planar I) (A.d I)) z + Modes.oscillating (A.coefficients I) z := by
  filter_upwards [A.expansion] with I hi z
  rw [quartic, horizontal_eq, hi z, Gram.split]
  rfl

theorem neighborhood : ∀ᶠ I in 𝓝 A.center,
    Midpoint.QuarticAt (Modes.primitive A.coefficients) I ∧
    ContinuousAt (fun J => (Gram.matrix (Gram.planar J) (A.d J)).det) I ∧
    ∀ z, fderiv ℝ (Modes.primitive A.coefficients) (I,z) (spinField (frequencies I) z) =
      Modes.oscillating (A.coefficients I) z := by
  obtain ⟨l,u,r,hi,_,W,_⟩ := Generator.shrink A.positive A.gap
    (P := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  have ho : IsOpen (box l u) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hd : ∀ᶠ I in 𝓝 A.center, ∀ i, AnalyticAt ℝ (fun J => A.d J i) I :=
    Filter.eventually_all.mpr fun i => (A.analytic i).eventually_analyticAt
  filter_upwards [ho.mem_nhds hi, hd] with I hI ht
  have hb : I ∈ Icc l u := ⟨fun i => (hI i trivial).1.le, fun i => (hI i trivial).2.le⟩
  have hq : Midpoint.QuarticAt (Modes.primitive A.coefficients) I :=
    Modes.homogeneous W hb (analytic_amplitudes W hb ht)
  exact ⟨hq, continuous_det W hb ht, Modes.solve W hb hq⟩

def generator : Generator where
  center := A.center
  positive := A.positive
  gap := A.gap
  G := Modes.primitive A.coefficients
  β := fun I => Gram.matrix (Gram.planar I) (A.d I)
  quarticAt := A.neighborhood.mono fun _ h => h.1
  invariant := A.neighborhood.mono fun _ h => Modes.invariant h.1
  solve := by
    filter_upwards [A.neighborhood, A.decomposition] with I h hd z
    rw [h.2.2 z, hd z, add_sub_cancel_left]
  symm := Filter.Eventually.of_forall fun _ => symmetric _ _
  regular := A.neighborhood.mono fun _ h => h.2.1
  torsion := A.torsion

include A in
theorem five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S :=
  A.generator.five_tori hc

end InclinationJet
end SpatialKAM.RPS
