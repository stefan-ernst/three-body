module

public import ThreeBody.PredictionWronskian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-73. The torque vanishes even for independently supplied
reciprocals. Differentiate the endpoint identity on the graph. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set

def moment (m : Body → ℚ) (x : Z) :=
  angular (fun i => (m i:ℝ)) (pos x) (vel x)

variable {m : Body → ℚ} {h : ℚ} {R : ℝ} {x y : Z}

theorem moment_smooth (m : Body → ℚ) : Differentiable ℝ (moment m) := by
  apply differentiable_pi.mpr
  intro k
  fin_cases k <;> simp [moment,angular,weighted,cross,pos,vel,Fin.sum_univ_three] <;> fun_prop

private theorem torque (m : Body → ℚ) (x : Z) (k : Body) :
    ∑ i, (m i:ℝ) * cross (pos x i)
      (vel (field (fun j => (m j:ℝ)) x) i) k = 0 := by
  fin_cases k <;> simp [vel,field,cross,Fin.sum_univ_three,edgeId] <;> ring

theorem cell_moment (arc : Cell.Arc m h R x y) : moment m y = moment m x := by
  obtain ⟨z,rfl,rfl,dz⟩ := arc
  funext k
  have rate (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun s => moment m (z s) k) 0 t := by
    let f := field (fun i => (m i:ℝ)) (z t)
    have edge (i : Body) : HasDerivAt (fun s => cross (pos (z s) i) (vel (z s) i) k)
        ((h:ℝ) * cross (pos (z t) i) (vel f i) k) t := by
      have dp (j l : Body) := (hasDerivAt_pi.mp (dz t ht).2 (.inl (.inl (i,j)))).fun_mul
        (hasDerivAt_pi.mp (dz t ht).2 (.inl (.inr (i,l))))
      fin_cases k
      · apply ((dp 1 2).fun_sub (dp 2 1)).congr_deriv
        simp [cross,f,pos,vel,field]; ring
      · apply ((dp 2 0).fun_sub (dp 0 2)).congr_deriv
        simp [cross,f,pos,vel,field]; ring
      · apply ((dp 0 1).fun_sub (dp 1 0)).congr_deriv
        simp [cross,f,pos,vel,field]; ring
    apply (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (edge i).const_mul (m i:ℝ))).congr_deriv
    simpa only [Finset.mul_sum,mul_left_comm (h:ℝ),mul_zero] using
      congrArg ((h:ℝ) * ·) (torque m (z t) k)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (CellLie.unit_change rate (fun _ _ => by simp)))

def graphStep (m : Body → ℚ) (h : ℚ) := realStep m h ∘ liftState

theorem Room.diff (a : Room x R) (safe : Cell.Safe m h R) :
    DifferentiableAt ℝ (graphStep m h) x := by
  have eq : graphStep m h = fun y => physicalFlow m h (1,y) := by
    funext y; simp [physicalFlow,graphStep]
  rw [eq]
  exact ((a.smooth safe (right_mem_Icc.mpr zero_le_one)).differentiableAt
    (by norm_num)).comp x (f := fun y => ((1:ℝ),y)) (by fun_prop)

theorem step_moment (a : Room x R) (safe : Cell.Safe m h R) (v : Z) :
    fderiv ℝ (moment m) (graphStep m h x) (fderiv ℝ (graphStep m h) x v) =
      fderiv ℝ (moment m) x v := by
  have same : moment m ∘ graphStep m h =ᶠ[𝓝 x] moment m := by
    filter_upwards [a.near] with y hy
    exact (cell_moment (step_arc safe hy.2.le)).trans (by rfl)
  exact DFunLike.congr_fun (((moment_smooth m _).hasFDerivAt.comp x
    (a.diff safe).hasFDerivAt).unique ((moment_smooth m _).hasFDerivAt.congr_of_eventuallyEq same)) v

end ThreeBody.PredictionTarget
