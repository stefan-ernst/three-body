module

import SpatialKAM.Newtonian
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.ComplexGlue
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.JetsAverage
import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.Symmetry
import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.DiagonalJet.Orbit
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.AsymptoticEntries.Projector
meta import Lean.Util.CollectAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit consistency check of the pre-KAM **secular** hypotheses.
This is a polynomial oscillator example, not a planetary chart. -/
noncomputable section
open KAM.Planetary MeasureTheory Set SpatialKAM

private def model (z : Active) : ℝ :=
  jet 0 0 1 (slow (a := 2) z.2) (slow (a := 2) z.1)

private theorem model_average (I : Fast) (p q : Slow) :
    secularAverage (fun _ => model) 0 I p q = jet 0 0 1 p q := by
  have he (φ : Fast) : model (assemble I φ p q) = jet 0 0 1 p q := by
    have hs (a : Fast) (b : Slow) : slow (a := 2) (Fin.append a b) = b :=
      funext (Fin.append_right a b)
    simp only [model, assemble, hs]
  have hπ : (fun _ : Fin 2 => (0 : ℝ)) ≤ fun _ => 2 * Real.pi := fun _ => by positivity
  unfold secularAverage
  simp only [he, setIntegral_const, measureReal_def, Set.pi_univ_Icc,
    Real.volume_Icc_pi_toReal hπ, Fin.prod_univ_two, smul_eq_mul, sub_zero, zpow_neg,
    zpow_natCast]
  field_simp

private def witness : Secular where
  l := fun _ => 1
  u := fun _ => 2
  R := 1
  hl _ := one_pos
  hlu _ := one_lt_two
  hR := one_pos
  P := model
  c := fun _ => 0
  ω := fun _ => 0
  β := fun _ => 1
  analytic := by
    intro z _
    have ha (i : Fin 3) : AnalyticAt ℝ (fun x : Active =>
        oscillatorAction (slow (a := 2) x.2) (slow (a := 2) x.1) i) z := by
      have hp := (analyticAt_pi_iff.mp (analyticAt_snd (𝕜 := ℝ) (p := z))) (Fin.natAdd 2 i)
      have hq := (analyticAt_pi_iff.mp (analyticAt_fst (𝕜 := ℝ) (p := z))) (Fin.natAdd 2 i)
      exact ((hp.pow 2).add (hq.pow 2)).div analyticAt_const (by norm_num)
    unfold model jet
    exact (analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun j _ =>
      analyticAt_const.mul (ha j))).add (analyticAt_const.mul
        (Finset.univ.analyticAt_fun_sum fun i _ => Finset.univ.analyticAt_fun_sum fun j _ =>
          (analyticAt_const.mul (ha i)).mul (ha j)))
  periodic := by
    intro z _ k
    have h : slow (a := 2) (z + shift k).1 = slow (a := 2) z.1 := by
      funext i
      simp [shift, fastShift, slow]
    unfold model
    rw [h, Prod.snd_add, show (shift k).2 = 0 from rfl, add_zero]
  symm _ _ := Matrix.isSymm_one
  regular := continuousOn_const
  torsion _ _ := by simp
  sixth := by
    intro I _
    exact ⟨1, one_pos, fun p q _ => by rw [model_average, sub_self, abs_zero]; positivity⟩

#check properlyDegenerateKAM
#print axioms KAM.Planetary.properlyDegenerateKAM
#check witness.cylinders
#print axioms witness
#print axioms Secular.cylinders
#print axioms center_zero
#print Secular
#print Chart
#print Physical
#check spatial_five_tori
#print axioms spatial_five_tori

open SpatialKAM.RPS
#check Window.safe
#print axioms Window.safe
#print axioms regular.inverse_analytic
#print axioms admissible.chart
#print axioms admissible.fibers
#print axioms admissible.spin
#check admissible.symplectic
#print axioms admissible.symplectic
#check admissible.pullback
#print axioms admissible.pullback
#check admissible.push
#print axioms admissible.push
#check Valid.relative
#print axioms Valid.relative
#check recoil_average
#print axioms recoil_average
#check Window.average
#print axioms Window.average
#print Change
#check Change.translate
#print axioms Change.translate
#check Change.average
#print axioms Change.average
#check Change.even
#print axioms Change.even
#print EvenJet
#check Change.remainder
#print axioms Change.remainder
#check Window.frame
#print axioms Window.frame
#check Window.horizontal_jet
#print axioms Window.horizontal_jet
#check Window.divisors
#print axioms Window.divisors
#check Ray.split
#print axioms Ray.split
#check Ray.coeff_zero
#print axioms Ray.coeff_zero
#print frequencies
#print quartic
#check Window.spatial_jet
#print axioms Window.spatial_jet
#print Normalization
#check Normalization.sixth
#print axioms Normalization.sixth
#print axioms Normalization.chart
#check Normalization.five_tori
#print axioms Normalization.five_tori
#check even_odd_chain
#print axioms even_odd_chain
#print QuarticStep
#check QuarticStep.transformed
#print axioms QuarticStep.normalization
#check QuarticStep.five_tori
#print axioms QuarticStep.five_tori
#check Midpoint.canonical
#print axioms Midpoint.canonical
#print axioms Midpoint.inverse
#print axioms Midpoint.jet
#print Generator
#check Generator.realization
#print axioms Generator.realization
#print axioms Modes.safe
#check Modes.solve
#print axioms Modes.solve
#print Gram.matrix
#print axioms Gram.split
#print axioms Gram.horizontal_eq
#print InclinationJet
#print axioms InclinationJet.generator
#check InclinationJet.five_tori
#print axioms InclinationJet.five_tori
#print axioms Gram.planar_limits
#print Gram.Limits
#check Gram.Limits.determinant
#print axioms Gram.Limits.determinant
#check Gram.Limits.realization
#print axioms Gram.Limits.realization
#check Vertical.formula
#print axioms Vertical.formula
#check Vertical.limit
#print axioms Vertical.limit
#check five_tori_of_mixed
#print axioms five_tori_of_mixed
#print axioms analytic_mean
#print axioms Axial.analytic
#print axioms Axial.reduction
#print axioms Axial.analytic_coeffs
#check Axial.expansion
#print axioms Axial.expansion
#print axioms Axial.realization
#check Axial.five_tori
#print axioms Axial.five_tori
#print axioms Mixed.acceleration
#print axioms Mixed.inner_radial
#print axioms Mixed.outer_radial
#print axioms Mixed.analytic
#print axioms Mixed.scale
#print axioms Mixed.inner
#print axioms Mixed.outer
#print axioms Mixed.inner_frame
#print axioms Mixed.outer_frame
#print axioms Mixed.trace_eq
#print axioms Mixed.inner_limit
#print axioms Mixed.outer_limit
#check Mixed.determinant
#print axioms Mixed.determinant
#check inclination_jet
#print axioms inclination_jet
#check quartic_step
#print axioms quartic_step
#check newtonian_five_tori
#print axioms newtonian_five_tori

-- The pinned source tree also contains an unsolved challenge statement.
-- Reject it and check all visible declarations, including upstream lemmas
-- not yet on the path to the final theorem. A printout alone never fails CI.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `LeanPool.FixedSunPlanetaryKAM.Challenge then
      throwError "LeanPool challenge statement imported"
    if (`LeanPool).isPrefixOf mod || (`SpatialKAM).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        if env.contains decl then
          let extra := (← collectAxioms decl).filter fun ax => !allowed.contains ax
          unless extra.isEmpty do
            throwError "{decl} from {mod} depends on {extra}"
          checked := checked + 1
  logInfo m!"Checked {checked} declarations from {modules} LeanPool and SpatialKAM modules"

#print axioms KAM.Planetary.compact_real_complexification
#print axioms KAM.Planetary.holomorphic_parametric_integral_gen
#print axioms KAM.Planetary.poincare_rotate
#print axioms KAM.Planetary.poincare_reflect
#print axioms KAM.Planetary.cell_integral_add
#print axioms KAM.Planetary.cell_integral_neg
#print axioms KAM.Planetary.SecularForm.integral_keplerLong_comp
#print axioms KAM.Planetary.SecularForm.avg_two
#print axioms KAM.Planetary.as_pi
