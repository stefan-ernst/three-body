module

public import EulerMode
public import Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Nonlinear correction to the decaying Euler shape mode. Physical time
starts at zero. Clamping the forcing before zero merely permits an
ordinary two-sided derivative at the launch. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerTail
open Space (E Triple3)
open Space.Newton Real Future Set
open scoped NNReal

abbrev Input := ↥(Ball R)
def path (y : Input) (t : ℝ) := trial t + correction y t
def defect (y : Input) (t : ℝ) :=
  M.accel (path y (max t 0)) - force (max t 0)

theorem W_le {t : ℝ} (ht : 0 ≤ t) : W t ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

theorem clearance (y : Input) {t : ℝ} (ht : 0 ≤ t) : Apart (path y t) (19/20) := by
  have h : ‖path y t-base t‖ ≤ 1/1000 := by
    rw [path,add_sub_right_comm]
    apply (norm_add_le _ _).trans
    have b := (size y t).trans (mul_le_of_le_one_right (by norm_num [R]) (W_le ht))
    linarith [show R = 1/10000000 by rfl,close t,amp_le ht]
  exact ((clear t).weaken (by norm_num : (19:ℝ)/20+2*(1/1000) ≤ 1)).move h

theorem stable {P Q : Triple3} (hp : Apart P (19/20)) (hq : Apart Q (19/20)) :
    ‖M.accel P-M.accel Q‖ ≤ 30*‖P-Q‖ := by
  apply (accel_lip M (by norm_num) hp hq le_rfl).trans
  exact mul_le_mul_of_nonneg_right (by norm_num [rate,M,Masses.total]) (norm_nonneg _)

theorem continuous_defect (y : Input) : Continuous (defect y) := by
  have h : LipschitzOnWith 30 M.accel {P | Apart P (19/20)} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro P hp Q hq
    simp only [dist_eq_norm,NNReal.coe_ofNat]
    exact stable hp hq
  have ct : Continuous trial := continuous_iff_continuousAt.mpr fun t => (motion t).continuousAt
  have cp : Continuous (path y) := ct.add (cont.smul y.val.continuous)
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun t =>
    (Space.Tidal.Scattering.turn_rate A B t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (dQ t).continuousAt
  have ca : Continuous amp := continuous_iff_continuousAt.mpr fun t => (dAmp t).continuousAt
  have cd : Continuous ddq := by
    simp only [show ddq = fun t => (-6:ℝ) • ((1:ℝ) • q t - (3*amp t) • e t) by
      funext t; simp [ddq,Transport.variation,radial,(axes t).1]]
    fun_prop
  have cf : Continuous force := by unfold force line shape; fun_prop
  have cm : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  exact (h.continuousOn.comp_continuous (cp.comp cm)
    (fun t => clearance y (le_max_right t 0))).sub (cf.comp cm)

theorem unclamp (t : ℝ) : W (max t 0) ≤ W t :=
  exp_le_exp.mpr (by linarith [le_max_left t (0:ℝ)])

def problem : Problem R where
  nonneg := by norm_num [R]
  F := defect
  maps y := by
    refine ⟨continuous_defect y,fun t => ?_⟩
    have ht := le_max_right t (0:ℝ)
    have hp := ((clear _).weaken
      (show 19/20+2*(40*amp (max t 0)) ≤ 1 by linarith [amp_le ht])).move (close _)
    have b := stable (clearance y ht) hp
    rw [show path y (max t 0)-trial (max t 0) = correction y (max t 0) by
      rw [path,add_sub_cancel_left]] at b
    apply (norm_sub_le_norm_sub_add_norm_sub _ (M.accel (trial (max t 0))) _).trans
    linarith only [b,size y (max t 0),residual ht,
      mul_le_mul_of_nonneg_left (unclamp t) (by norm_num [R] : 0 ≤ R)]
  lip y z := by
    refine ⟨(continuous_defect y).sub (continuous_defect z),fun t => ?_⟩
    have ht := le_max_right t (0:ℝ)
    simp only [defect,sub_sub_sub_cancel_right]
    apply (stable (clearance y ht) (clearance z ht)).trans
    rw [path,path,add_sub_add_left_eq_sub,correction,correction,← smul_sub,norm_smul,
      Real.norm_of_nonneg (positive _).le,← dist_eq_norm,mul_assoc,mul_comm (dist y z)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (unclamp t)
      (BoundedContinuousFunction.dist_coe_le_dist _) dist_nonneg (positive _).le) (by norm_num)

def root : Input := problem.fixed.choose
theorem root_eq : problem.step root = root := problem.fixed.choose_spec.1

theorem convergence (z : Input) (n : ℕ) :
    dist (problem.step^[n] z) root ≤ (5/6:ℝ)^n*(2*R) :=
  problem.fixed.choose_spec.2 z n

def X := path root
def V := speed + -(tail (defect root))

theorem solves : Solves (weights M) (Ici 0) (fun t => unpack (X t)) (fun t => unpack (V t)) := by
  apply (solves_iff M _ _ _).mpr
  intro t ht
  simp only [pack_unpack]
  obtain ⟨a,b,_⟩ := problem.solve root root_eq t
  have eq : problem.F root t = M.accel (X t)-force t := by
    change defect root t = _
    rw [defect,max_eq_left ht]; rfl
  rw [eq] at b
  have d := (motion' t).add b
  rw [add_sub_cancel] at d
  exact ⟨(clearance root ht).ordinary (by norm_num),(motion t).add a,d⟩

theorem forecast (t : ℝ) :
    ‖X t-trial t‖ ≤ R*W t ∧ ‖V t-speed t‖ ≤ 6*R*W t := by
  rw [X,path,add_sub_cancel_left,V,Pi.add_apply,Pi.neg_apply,add_sub_cancel_left,norm_neg]
  exact ⟨size root t,(problem.solve root root_eq t).2.2⟩

/-- Iteration accuracy for both pieces of the real launch. Each iterate
still involves integrals, not a finite quadrature algorithm. -/
theorem launch (z : Input) (n : ℕ) :
    let y := problem.step^[n] z
    let err := (5/6:ℝ)^n*(2*R)
    ‖path y 0-X 0‖ ≤ err ∧ ‖speed 0-tail (defect y) 0-V 0‖ ≤ 5*err := by
  let y := problem.step^[n] z
  have b : dist y root ≤ (5/6:ℝ)^n*(2*R) := convergence z n
  have h := (problem.lip y root).integrate
  rw [(problem.maps y).sub (problem.maps root)] at h
  have v := h.bound 0
  change ‖tail (defect y) 0-tail (defect root) 0‖ ≤ _ at v
  rw [show W 0 = 1 by norm_num [W]] at v
  dsimp only
  constructor
  · rw [X,path,path,add_sub_add_left_eq_sub,correction,correction,
      show W 0 = 1 by norm_num [W],one_smul,one_smul,← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans b
  · rw [V,Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,sub_sub_sub_cancel_left,norm_sub_rev]
    exact v.trans (by linarith)

/-- At late times the elementary trial suffices, even at growing precision. -/
theorem late (p : ℕ) {t : ℝ} (ht : (p:ℝ) ≤ 6*t) :
    ‖X t-trial t‖ ≤ 1/2^p ∧ ‖V t-speed t‖ ≤ 1/2^p := by
  have h : (2:ℝ)^p ≤ exp (6*t) := by
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) p).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr ht
  have b : W t ≤ 1/2^p := by
    rw [W,neg_mul,exp_neg,one_div]
    exact inv_anti₀ (by positivity) h
  exact ⟨(forecast t).1.trans ((mul_le_of_le_one_left (positive t).le
    (by norm_num [R] : R ≤ 1)).trans b),
    (forecast t).2.trans ((mul_le_of_le_one_left (positive t).le
    (by norm_num [R] : 6*R ≤ 1)).trans b)⟩

theorem small_error {t : ℝ} (ht : 0 ≤ t) : R*W t ≤ amp t/10 := by
  have h := exp_le_exp.mpr (show -6*t ≤ -L*t by nlinarith [limits.2])
  unfold R W amp
  linarith

theorem approach {t : ℝ} (ht : 0 ≤ t) :
    ‖X t-base t‖ ≤ 41*amp t ∧ ‖V t-line (f t)‖ ≤ 201*amp t := by
  have h : ‖dq t‖ ≤ 10*amp t := by
    rw [dq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (amp_pos t).le,norm_neg,
      Real.norm_of_nonneg (by linarith [limits.1] : 0 ≤ L)]
    have a := norm_sub_le (f t) (c • e t)
    rw [norm_smul,Real.norm_of_nonneg tilt.1.le,(axes t).1,(axes t).2.1] at a
    nlinarith [tilt.2,limits.2,small t,norm_nonneg (q t),amp_pos t]
  have b : ‖dq t‖ ≤ 200*amp t := by linarith [amp_pos t]
  have u : ‖speed t-line (f t)‖ ≤ 200*amp t := by
    rw [speed,add_sub_cancel_left]
    exact join_bound b (by
      change ‖(-20:ℝ) • dq t‖ ≤ _
      rw [norm_smul]; norm_num; linarith) b
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (trial t) _).trans
    linarith [(forecast t).1,close t,small_error ht,amp_pos t]
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (speed t) _).trans
    linarith [(forecast t).2,small_error ht,amp_pos t]

theorem bounded {t : ℝ} (ht : 0 ≤ t) : ‖X t‖ ≤ 2 ∧ ‖V t‖ ≤ 2 := by
  have a := norm_le_norm_sub_add (X t) (base t)
  have b := norm_le_norm_sub_add (V t) (line (f t))
  rw [show ‖base t‖ = 1 by simp [base,line,Prod.norm_def,(axes t).1]] at a
  rw [show ‖line (f t)‖ = 1 by simp [line,Prod.norm_def,(axes t).2.1]] at b
  constructor <;> linarith [(approach ht).1,(approach ht).2,amp_le ht]

end ThreeBody.Foundation.EulerTail
