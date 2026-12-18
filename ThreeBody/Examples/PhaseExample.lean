module

public import ThreeBody.PhasePacking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An exact rational control for the packing bound. As in the TB-39
benchmark, the outer bodies turn with unit angular speed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PhaseDrift.Rotation
open Real

def mass : Body → ℝ := fun _ => 4/5
def sign : Body → ℝ := ![-1,0,1]
def x : Path 3 := fun t i k => sign i * ![cos t,sin t,0] k
def v : Path 3 := fun t i k => sign i * ![-sin t,cos t,0] k

theorem edge (t : ℝ) (i j : Body) :
    separation (x t i) (x t j) = |sign j-sign i| := by
  apply (sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (abs_nonneg _)).mpr
  rw [sq_abs,Fin.sum_univ_three]
  simp [x]
  calc
    _ = (sign j-sign i)^2 * (cos t^2+sin t^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,mul_one]

theorem gravity (t : ℝ) (i k : Body) : accel mass (x t) i k = -x t i k := by
  fin_cases i <;> simp only [accel,Fin.sum_univ_three,edge] <;>
    norm_num [mass,x,sign] <;> ring

theorem safe : Safe mass x v 3 := by
  refine ⟨⟨by intro i; norm_num [mass],?_,?_,?_⟩,by norm_num,by intro i; norm_num [mass],
    by norm_num [mass,Fin.sum_univ_three],?_,?_⟩
  · intro t _ i j ij
    rw [edge]
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | norm_num [sign]
  · intro t _ i k
    fin_cases k
    · exact (hasDerivAt_cos t).const_mul (sign i)
    · exact (hasDerivAt_sin t).const_mul (sign i)
    · simpa [x,v] using hasDerivAt_const t (0:ℝ)
  · intro t _ i k
    rw [gravity]
    fin_cases k
    · simpa [x,v] using ((hasDerivAt_sin t).neg.const_mul (sign i))
    · simpa [x,v] using ((hasDerivAt_cos t).const_mul (sign i))
    · simpa [x,v] using hasDerivAt_const t (0:ℝ)
  · intro t _ i j ij
    rw [edge]
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | norm_num [sign]
  · intro t _ i k
    fin_cases i <;> fin_cases k <;> norm_num [v,sign] <;>
      linarith [abs_sin_le_one t,abs_cos_le_one t]

theorem launch (a : ℚ) :
    pos x a 0 = ![![-((a:ℝ)^2)⁻¹,0,0],![0,0,0],![((a:ℝ)^2)⁻¹,0,0]] ∧
    vel v a 0 = ![![0,-(a:ℝ),0],![0,0,0],![0,(a:ℝ),0]] := by
  constructor <;> funext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [pos,vel,x,v,sign]

def schedule : Schedule 3 where
  L := 5832
  D := 1/2^24
  large := by norm_num
  late := by norm_num [rate,width]
  pos := by norm_num
  small := by norm_num
  early := by norm_num [lag,width]

theorem gap : schedule.gap = 3/2^24 := by
  norm_num [Schedule.gap,schedule,rate,width]

end ThreeBody.PhaseDrift.Rotation
