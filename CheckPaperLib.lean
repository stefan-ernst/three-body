import ThreeBody.DateMetric
import PaperLib.Analysis.ODE.AutonomousJet
import PaperLib.Analysis.ODE.Floquet
import PaperLib.Analysis.ODE.ParametricAnalytic
import PaperLib.Analysis.ODE.Wronskian
import PaperLib.Dynamics.Hamiltonian.StripFourierSolver
import PaperLib.Dynamics.Torus.KroneckerContinuous

/-! TB-56. Optional interoperability check with PaperLib v4.36.0.
See research/proof-reuse.md for pins, build instructions and scope. -/

namespace ThreeBody.DateMetric

/-- Coercivity along a periodic trial line, with no supplied variational
solution. The generator itself need only be continuous and bounded. -/
theorem periodic_lower_of_continuous
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B : ℝ → V →L[ℝ] V} {a J τ : ℝ}
    (hd : 0 ≤ a+2*J) (cont : Continuous B) (hb : ∀ t, ‖B t‖ ≤ J)
    (hp : 0 < τ) (per : Function.Periodic P τ) (init : ∀ x, 0 ≤ P 0 x x)
    (symm : ∀ t x y, P t x y = P t y x)
    (form : ∀ t, ∃ Q, HasDerivAt P Q t ∧
      ∀ x, Q x x + 2 * P t x (B t x) ≤ a * P t x x - ‖x‖^2 / 2)
    (s : ℝ) (x : V) : ‖x‖^2 ≤ 2*(a+2*J)*P s x x := by
  apply periodic_lower hd hb hp per init symm form _ s x
  intro t v
  refine ⟨fun r => TauCeti.linearPropagator B r t v, ?_,
    TauCeti.hasDerivAt_linearPropagator_apply cont t v⟩
  simp only [TauCeti.linearPropagator_self cont, one_apply_eq_self]

end ThreeBody.DateMetric

#print axioms ThreeBody.DateMetric.periodic_lower_of_continuous
#print axioms TauCeti.linearPropagator_self
#print axioms TauCeti.hasDerivAt_linearPropagator_apply
#print axioms TauCeti.linearPropagator_mul_swap
#print axioms TauCeti.hasDerivAt_linearPropagator_right
#print axioms TauCeti.eq_linearPropagator_apply_add_integral
#print axioms TauCeti.monodromyOp_natCast_mul
#print axioms TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
#print axioms TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant
#print axioms ODE.exists_unique_parametric_fundamentalMatrix_analytic
#print axioms ODE.iteratedDeriv_eq_autonomousJet_on
#print axioms Dynamics.norm_stripFourierCoeff_le
#print axioms Dynamics.eq_fourierSum_of_differentiableOn_complexStrip
#print axioms Dynamics.fderiv_fourierSum_ofRealVec
#print axioms Dynamics.stripHomologicalSol_spec
#print axioms Dynamics.hyperbolic_normal_homological_resolvent
#print axioms Dynamics.exists_periodic_strip_complexification
#print axioms UnitAddTorus.denseRange_pos_smul_torusMk
