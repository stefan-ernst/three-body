module
public import ThreeBody.ClippedForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Whole-curve iteration with a fixed polynomial interaction. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape Escape.Power Escape.Coupling Flyby Set

def rhs (a : Input) (w : Polynomial ℝ) (u : Flyby.Curve) (t : ℝ) : State :=
  (U t^2)⁻¹ • lift (model a w (point a u t))

def loop (a : Input) (w : Polynomial ℝ) : ℕ → Flyby.Curve
  | 0 => fun _ => 0
  | j+1 => integral (rhs a w (loop a w j))

def vel (a : Input) (w : Polynomial ℝ) (j : ℕ) : Path 3 :=
  fun t => a.v + part (loop a w j t)

variable (a : Input) (w : Polynomial ℝ) {t : ℝ}

theorem regular {u : ℝ → State} (hu : ContinuousOn u ray) :
    ContinuousOn (rhs a w u) ray := by
  have c : ContinuousOn (fun t => lift (model a w (point a u t))) ray := by
    have p := point_cont a hu
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => ?_
    apply Complex.continuous_ofReal.comp_continuousOn
    unfold model Cert.Plan.weighted
    apply continuousOn_finsetSum
    intro j _
    by_cases ij : i = j
    · simp only [ite_eq_left ij]; exact continuousOn_const
    simp only [ite_eq_right ij]
    apply ContinuousOn.mul (by fun_prop)
    exact w.continuous.comp_continuousOn (by unfold separation; fun_prop)
  have cu : ContinuousOn (fun t => U t^2) ray := by unfold U; fun_prop
  exact (cu.inv₀ (fun _ hs => pow_ne_zero _ (Power.up hs).ne')).smul c

theorem cont (j : ℕ) : ContinuousOn (loop a w j) ray := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    exact (prim_cont (regular a w ih)).congr fun s hs => integral_eq _ hs

theorem real_loop (j : ℕ) (ht : 0 ≤ t) :
    lift (part (loop a w j t)) = loop a w j t := by
  cases j with
  | zero => funext i k; simp [loop,lift,part]
  | succ j =>
    rw [loop,integral_eq _ ht]
    apply lift_prim (regular a w (cont a w j)) _ ht
    intro s _
    funext i k
    simp only [lift,part,rhs,Pi.smul_apply,Complex.real_smul,← Complex.ofReal_mul,
      Complex.ofReal_re]

@[simp] theorem initial (j : ℕ) : vel a w j 0 = a.v := by
  funext i k
  cases j <;> simp [vel,part,loop,integral,prim]

theorem dx (j : ℕ) (ht : 0 ≤ t) (i k : Body) :
    HasDerivAt (fun s => track a (loop a w j) s i k) (vel a w j t i k) t :=
  (line_deriv _ _ t).fun_add (integral_deriv (cont a w j) ht i k)

theorem dv (j : ℕ) (ht : 0 ≤ t) (i k : Body) :
    HasDerivAt (fun s => vel a w (j+1) s i k)
      (model a w (point a (loop a w j) t) i k/U t^2) t := by
  apply ((integral_deriv (regular a w (cont a w j)) ht i k).const_add (a.v i k)).congr_deriv
  simp only [part,rhs,Pi.smul_apply,lift,Complex.real_smul,← Complex.ofReal_mul,
    Complex.ofReal_re,div_eq_inv_mul]

theorem normalize (p : Triple) (ht : 0 ≤ t) (i k : Body) :
    accel a.m p i k = accel a.m ((U t)⁻¹ • p) i k / U t^2 := by
  simp only [accel,scaled _ (Power.up ht),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp
  · have := Power.up ht
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv,mul_pow]
    field_simp

def W (N : ℕ) (t : ℝ) := Real.exp (N*(t/U t))

theorem dw (N : ℕ) (ht : 0 ≤ t) : HasDerivAt (W N) (N*W N t/U t^2) t := by
  apply ((((hasDerivAt_id' t).fun_div du (Power.up ht).ne').const_mul (N:ℝ)).exp).congr_deriv
  unfold W U
  ring

theorem weight (N : ℕ) (ht : 0 ≤ t) : 1 ≤ W N t ∧ W N t ≤ 2^N := by
  have := Power.up ht
  have l : t/U t ≤ 1/2 := (div_le_iff₀ this).mpr (by unfold U; linarith)
  refine ⟨Real.one_le_exp (by positivity),?_⟩
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) N))).trans
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)) _

end ThreeBody.Spatial.Clip
