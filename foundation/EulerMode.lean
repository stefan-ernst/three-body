module

public import FutureIntegral
public import ThreeBody.SpatialKeplerRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A decaying shape mode in inertial coordinates, with a certified
nonlinear force residual. The approximate path is not itself a solution. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerTail
open Space (E Triple3)
open Space.Newton Space.Newton.Transport Space.Tidal.Scattering Real Future
open scoped RealInnerProductSpace

def M : Masses := ⟨20/7,2/7,20/7,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def L := √(2+√69)
def c := 2*L/(L^2+5)
def amp (t : ℝ) := exp (-L*t)/1000000
def R : ℝ := 1/10000000

theorem exp_unit : exp 1 ≤ 4 := by
  have h := exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  nlinarith [exp_pos (1/2)]

theorem limits : 3 < L ∧ L < 4 := by
  have h : 7 < √(69:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have u : √(69:ℝ) < 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

theorem tilt : 0 < c ∧ c < 1 := by
  have := limits.1
  unfold c
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem eigen : L^2-1+2*L*c = 12 ∧ (L^2-1)*c-2*L = -6*c := by
  have sq : L^2 = 2+√69 := Real.sq_sqrt (by positivity)
  unfold c
  constructor
  · field_simp
    nlinarith [sq,congrArg (fun u : ℝ => u^2) sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 69)]
  · field_simp
    ring

def A : E := EuclideanSpace.single 0 1
def B : E := EuclideanSpace.single 1 1
def e := turn A B
def f := side A B

theorem axes (t : ℝ) : ‖e t‖ = 1 ∧ ‖f t‖ = 1 ∧ ⟪e t,f t⟫ = 0 := by
  have h : Frame A B 0 0 := by constructor <;> norm_num [A,B,EuclideanSpace.inner_single_left]
  have ht : Frame (e t) (f t) 0 0 := by simpa [e,f,turn,side] using h.turning t
  obtain ⟨u,v,w⟩ := ht
  simp at u v w
  exact ⟨u.resolve_right (by linarith [norm_nonneg (e t)]),
    v.resolve_right (by linarith [norm_nonneg (f t)]),w⟩

def line (w : E) : Triple3 := (-w,0,w)
def shape (w : E) : Triple3 := (w,(-20:ℝ) • w,w)
def base (t : ℝ) := line (e t)
def q (t : ℝ) := amp t • (e t + c • f t)
def dq (t : ℝ) := amp t • (f t - c • e t) + (-L) • q t
def ddq (t : ℝ) := (-6:ℝ) • variation (e t) (q t)
def trial (t : ℝ) := base t + shape (q t)
def speed (t : ℝ) := line (f t) + shape (dq t)
def force (t : ℝ) := line (-e t) + shape (ddq t)

theorem amp_pos (t : ℝ) : 0 < amp t := by unfold amp; positivity
theorem radial (t : ℝ) : ⟪e t,q t⟫ = amp t := by
  rw [q,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    (axes t).2.2,real_inner_self_eq_norm_sq,(axes t).1]
  ring

theorem dAmp (t : ℝ) : HasDerivAt amp (-L*amp t) t := by
  convert! (((hasDerivAt_id' t).const_mul (-L)).exp.div_const 1000000) using 1
  unfold amp
  ring

theorem dQ (t : ℝ) : HasDerivAt q (dq t) t := by
  have h : HasDerivAt (fun u => e u + c • f u) (f t + c • (-e t)) t :=
    (turn_rate A B t).add ((side_rate A B t).const_smul c)
  convert! (dAmp t).smul h using 1
  unfold dq q
  module

theorem dDQ (t : ℝ) : HasDerivAt dq (ddq t) t := by
  have h : HasDerivAt (fun u => f u - c • e u) (-e t-c • f t) t :=
    (side_rate A B t).sub ((turn_rate A B t).const_smul c)
  convert! ((dAmp t).smul h).add ((dQ t).const_smul (-L)) using 1
  rw [ddq,variation,radial,(axes t).1]
  unfold dq q
  match_scalars <;> norm_num <;> linarith [congrArg (fun x : ℝ => x * amp t) eigen.1,
    congrArg (fun x : ℝ => x * amp t) eigen.2]

private theorem dLine {w : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt w v t) :
    HasDerivAt (fun u => line (w u)) (line v) t :=
  h.neg.prodMk ((hasDerivAt_const t (0:E)).prodMk h)

private theorem dShape {w : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt w v t) :
    HasDerivAt (fun u => shape (w u)) (shape v) t :=
  h.prodMk ((h.const_smul (-20:ℝ)).prodMk h)

theorem motion (t : ℝ) : HasDerivAt trial (speed t) t :=
  (dLine (turn_rate A B t)).add (dShape (dQ t))

theorem motion' (t : ℝ) : HasDerivAt speed (force t) t :=
  (dLine (side_rate A B t)).add (dShape (dDQ t))

theorem clear (t : ℝ) : Apart (base t) 1 := by
  simp only [Apart,base,line,sub_neg_eq_add,zero_add,sub_zero,← two_smul ℝ,norm_smul,(axes t).1]
  norm_num

theorem circular (t : ℝ) : M.accel (base t) = line (-e t) := by
  simp only [Masses.accel,M,base,line,sub_neg_eq_add,zero_add,sub_zero,← two_smul ℝ,
    pull,norm_smul,(axes t).1,Prod.mk.injEq]
  norm_num
  constructor <;> module

theorem linear (t : ℝ) :
    gravity M (change (base t) (trial t-base t)) = shape (ddq t) := by
  have sc (a : ℝ) : variation (e t) (a • q t) = a • variation (e t) (q t) := by
    rw [variation,variation,real_inner_smul_right]
    module
  have g : gaps (trial t-base t) = ((-21:ℝ) • q t,(21:ℝ) • q t,0) := by
    rw [trial,add_sub_cancel_left]
    simp only [gaps,shape,Prod.mk.injEq]
    exact ⟨by module,by module,by module⟩
  rw [change,g]
  simp only [gaps,base,line,sub_neg_eq_add,zero_add,sub_zero,sc,gravity,M,shape,
    ddq,Prod.mk.injEq,show variation (e t+e t) 0 = 0 by simp [variation]]
  exact ⟨by module,by module,by module⟩

theorem small (t : ℝ) : ‖q t‖ ≤ 2*amp t := by
  rw [q,norm_smul,Real.norm_of_nonneg (amp_pos t).le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (amp_pos t).le
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg tilt.1.le,(axes t).1,(axes t).2.1]
  linarith [tilt.2]

theorem close (t : ℝ) : ‖trial t-base t‖ ≤ 40*amp t := by
  rw [trial,add_sub_cancel_left]
  have h : ‖q t‖ ≤ 40*amp t := by linarith [small t,amp_pos t]
  exact join_bound h (by
    change ‖(-20:ℝ) • q t‖ ≤ _
    rw [norm_smul]; norm_num; linarith [small t]) h

variable {t : ℝ}
theorem amp_le (ht : 0 ≤ t) : amp t ≤ 1/1000000 := by
  have := limits.1
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith : -L*t ≤ 0))
    (by norm_num)

theorem square (ht : 0 ≤ t) : (amp t)^2 ≤ W t/10^12 := by
  have h := exp_le_exp.mpr (show -L*t + -L*t ≤ -6*t by nlinarith [limits.1])
  rw [exp_add] at h
  unfold amp W
  linarith

theorem residual (ht : 0 ≤ t) :
    ‖M.accel (trial t)-force t‖ ≤ 6*R*W t := by
  have hp := (clear t).weaken (show 19/20+2*(40*amp t) ≤ 1 by linarith [amp_le ht])
  have h := gravity_norm M (pulls_error (by norm_num : (0:ℝ)<19/20) hp (close t))
  rw [← gravity_sub,← gravity_sub,linear] at h
  change ‖M.accel (trial t)-M.accel (base t)-shape (ddq t)‖ ≤ _ at h
  rw [circular,sub_sub] at h
  refine h.trans ?_
  norm_num [M,Masses.total,R]
  linarith [square ht,positive t]

end ThreeBody.Foundation.EulerTail
