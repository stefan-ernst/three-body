module

public import ThreeBody.ReturnField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! TB-98. The time and spatial rotation columns, including the
reciprocal equations off the physical graph. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Symmetry
open BlockArc PredictionTarget

variable (p : Body → ℚ) (h : ℚ)

abbrev drift (p : Body → ℚ) := field (fun i => (p i:ℝ))

theorem time : Symmetry p h (drift p) := by
  have hol (x : Z) : AnalyticAt ℝ (drift p) x := by
    have c (i) := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Coord => ℝ) i).analyticAt x
    apply analyticAt_pi_iff.mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e)
    · exact c _
    · simp only [drift,field,pos]
      refine Finset.univ.analyticAt_fun_sum fun j _ => ?_
      split
      · exact analyticAt_const
      exact (analyticAt_const.mul ((c _).sub (c _))).mul ((c _).pow 3)
    simp only [drift,field,pos,vel]
    refine ((c _).pow 3).neg.mul (Finset.univ.analyticAt_fun_sum fun j _ => ?_)
    exact ((c _).sub (c _)).mul ((c _).sub (c _))
  refine ⟨hol,fun z => ?_⟩
  have d := (hol z).differentiableAt.hasFDerivAt.const_smul (h:ℝ)
  change _ = fderiv ℝ ((h:ℝ) • drift p) z _
  rw [d.fderiv,vector,map_smul]
  rfl

private def quadratic (e : V3) (z : Z) : Z
  | .inl _ => 0
  | .inr a => -z (.inr a)^3 * ∑ k,
      (pos (rotation e z) (right a) k - pos (rotation e z) (left a) k) *
      (vel (rotation e z) (right a) k - vel (rotation e z) (left a) k)

private theorem expansion (e : V3) (z : Z) (t : ℝ) :
    drift p (z + t • rotation e z) =
      drift p z + t • rotation e (drift p z) + t^2 • quadratic e z := by
  funext i
  rcases i with ((⟨i,k⟩|⟨i,k⟩)|a)
  · fin_cases k <;> simp [drift,field,rotation,physical,cross,pos,vel,quadratic]
  · fin_cases k <;>
      simp [drift,field,rotation,physical,cross,pos,vel,quadratic,Finset.mul_sum,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    all_goals
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> ring
  simp [drift,field,rotation,physical,cross,pos,vel,quadratic,Fin.sum_univ_three]
  ring

theorem spin (e : V3) : Symmetry p h (rotation e) := by
  refine ⟨fun z => (rotateL e).analyticAt z,fun z => ?_⟩
  have d : HasDerivAt (fun t : ℝ => drift p (z + t • rotation e z))
      (rotation e (drift p z)) 0 := by
    simp_rw [expansion]
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (rotation e (drift p z))).const_add
      (drift p z)).fun_add (((hasDerivAt_id' (0:ℝ)).fun_pow 2).smul_const (quadratic e z))
  have cv : ContDiff ℝ 1 (vector p h) := smooth_field _ _
  have der := (cv.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (launch_line (rotation e z) z 0).snd (by simp)
  change fderiv ℝ (rotateL e) z ((h:ℝ) • drift p z) = _
  rw [(rotateL e).hasFDerivAt.fderiv,map_smul]
  exact (d.const_smul (h:ℝ)).unique der

end ThreeBody.ReturnRows.Symmetry
