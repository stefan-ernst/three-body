module

public import ThreeBody.EndpointEllipseCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. Direct prediction from local rounding bounds and one residual.
The masked learner and its algebraic coverage premise are not needed. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase.Eccentric
open BlockArc BlockCheck Complex
open BlockLearn (ulp)

theorem motion (T : ℝ) (p : ℕ) (date : ℚ) :
    Spatial.Clip.Arc (launch date p).input (fun t => pos (path t)) (fun t => vel (path t)) T := by
  have zero : timeMap.symm 0 = 0 := timeMap.symm_apply_eq.mpr (by
    change 0 = elapsed 0
    simp [elapsed])
  refine ⟨⟨?_,fun t _ => (regular (timeMap.symm t)).1,?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [launch,Query.input,masses]
  · intro t _ i k
    exact hasDerivAt_pi.mp (rate t) (.inl (.inl (i,k)))
  · intro t _ i k
    apply (hasDerivAt_pi.mp (rate t) (.inl (.inr (i,k)))).congr_deriv
    rw [field,accel]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    rename_i ne
    have eq : path t (.inr (edgeId i j)) = (separation (pos (path t) i) (pos (path t) j))⁻¹ :=
      (congrFun (regular (timeMap.symm t)).2.symm _).trans (reciprocal _ _ i j ne)
    rw [eq,inv_pow,div_eq_mul_inv]
    rfl
  · funext i k
    fin_cases i <;> fin_cases k <;> norm_num [path,zero,pos,orbit,state,unitAt,launch,Query.input]
  · funext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [path,zero,vel,orbit,state,radius,unitAt,launch,Query.input]

theorem direct (T : ℚ) (p m : ℕ) (A : ℕ → ℂ) (s : ℝ) (z : ℂ)
    (base : ‖A 0 - exp (((T:ℝ)/2^m:ℝ) * I)‖ ≤ 7 * ulp (p+10*m+48))
    (step : ∀ j < m, ‖A (j+1) - A j ^ 2‖ ≤ 2 * ulp (p+10*m+48))
    (eval : ‖z - A m * exp (I * ((3/5*s : ℝ) : ℂ))‖ ≤ 31 * ulp (p+32))
    (test : |s-z.im| ≤ 4096 * ulp (p+32)) :
    Correct (launch T p).input T p (state z) := by
  let h := T / 2^m
  have start : rotation h 0 = exp (((T:ℝ)/2^m:ℝ) * I) := by simp [rotation,h]
  have ht : p+10*m+48 = p+8*m+32+2*m+16 := by omega
  rw [ht,← start] at base
  rw [ht] at step
  have bound := ladder (U := rotation h) (A := A) (fun _ => norm_exp_ofReal_mul_I _)
    (fun j _ => rotation_sq h j) base step m le_rfl
  let a := timeMap.symm (T:ℝ)
  have eq : rotation h m = mean (3/5) (unitAt a) := by
    have ph := phase a
    rw [clock,extract] at ph
    rw [ph,rotation,show timeMap a = (T:ℝ) from timeMap.apply_symm_apply _]
    unfold h
    push_cast
    field_simp
  rw [eq] at bound
  have close : ‖z - mean (3/5) (unitAt a) * exp (I * ((3/5*s : ℝ) : ℂ))‖ ≤ 32*ulp (p+32) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A m * exp (I * ((3/5*s : ℝ) : ℂ))) _).trans
    rw [← sub_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,mul_one]
    rw [mul_comm I] at eval
    linarith [bound.trans (BlockLearn.ulp_anti (show p+32 ≤ p+8*m+32 by omega))]
  have err := (residual_readout (unit_norm a) close test).2
  have sol := motion T p T
  refine ⟨_,_,sol,fun _ _ other _ ht => sol.unique other ht,?_⟩
  apply BlockArc.readout (y := path T) (r := 1/(10*2^p)) _ le_rfl
  · intro i
    rw [abs_sub_comm]
    apply (err i).trans
    unfold ulp
    rw [pow_add]
    field_simp
    norm_num
  · change ‖PredictionTarget.liftState (orbit a) - orbit a‖ < _
    rw [(regular a).2,sub_self,norm_zero]
    positivity

end ThreeBody.EndpointDiscovery.Phase.Eccentric
