module

public import Bridge
public import ReturnGap
public import ThreeBody.SpatialKeplerLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Rational Euler launches: a Kepler ellipse and its opposite about
the stationary middle mass. Compare uniform and orbital clocks. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerClock
open Space (E)
open Space.Tidal.Scattering Real ReturnClock

def masses : Masses := ⟨4/5,4/5,4/5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Keep the launch speed at 2 and the effective gravity at 1. The
semimajor axis is `1/K²`; the launch radius is rational for rational K². -/
structure Scale where
  K : ℝ
  low : 1 ≤ K
  high : K^2 ≤ 2

namespace Scale
variable (s : Scale)

theorem pos : 0 < s.K := zero_lt_one.trans_le s.low

def ecc := (4-s.K^2)/(4+s.K^2)
def axis := 4*s.K/(4+s.K^2)
def initial := 2/(4+s.K^2)
def period := 2*π/s.K^3

theorem eccentric : 0 < s.ecc ∧ s.ecc < 1 := by
  have := s.pos
  unfold ecc
  exact ⟨div_pos (by linarith [s.high]) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem duration : 0 < s.period := by
  have := s.pos
  unfold period
  positivity

def orbit : Ellipse where
  first := EuclideanSpace.single 0 1
  second := EuclideanSpace.single 1 s.axis
  p := 0
  q := s.ecc
  frame := by
    constructor <;> norm_num [EuclideanSpace.inner_single_left,sq_abs]
    unfold ecc axis
    field_simp
    ring
  regular := by nlinarith [s.eccentric.1,s.eccentric.2]

def X := s.orbit.position 1 s.K
def V := s.orbit.velocity 1 s.K
def line (w : E) : Bodies E := (-w,0,w)
def x : Path 3 := fun t => unpack (line (s.X t))
def v : Path 3 := fun t => unpack (line (s.V t))
def radius (t : ℝ) := separation (s.x t 1) (s.x t 2)

theorem binary : Binary 1 s.X s.V s.period := by
  simpa only [X,V,period,div_one] using s.orbit.binary (k:=1) one_pos s.pos

private theorem twice (w : E) : pull (w+w) = (1/4:ℝ) • pull w := by
  rw [← two_smul ℝ w,pull,pull,norm_smul,mul_pow,mul_inv,smul_smul,smul_smul]
  norm_num
  module

theorem force (w : E) : masses.accel (line w) = line ((-1:ℝ) • pull w) := by
  simp only [Masses.accel,line,masses,sub_neg_eq_add,zero_add,sub_zero,twice,one_smul,
    Prod.mk.injEq]
  constructor
  · module
  constructor <;> module

theorem solves : Solves (weights masses) Set.univ s.x s.v := by
  apply (solves_iff masses _ _ _).mpr
  intro t _
  simp only [x,v,pack_unpack,force]
  refine ⟨?_,?_,?_⟩
  · have pos := s.binary.clear t
    simp only [Sundman.ordinary,Gaps.regular,leftGap,rightGap,line,sub_neg_eq_add,
      zero_add,sub_zero,← two_smul ℝ,norm_smul]
    exact ⟨pos,pos,mul_pos (by norm_num) pos⟩
  · have h := s.binary.velocity t
    exact h.neg.prodMk ((hasDerivAt_const t (0:E)).prodMk h)
  · have h := s.binary.force t
    exact h.neg.prodMk ((hasDerivAt_const t (0:E)).prodMk h)

private theorem zeroAngle : s.orbit.solve 0 = 0 := by
  apply s.orbit.strict.injective
  rw [s.orbit.solved]
  simp [Ellipse.mean,Ellipse.rise,turn,orbit]

theorem peri : 1/s.K^2 * (1-s.ecc) = s.initial := by
  have := s.pos
  unfold ecc initial
  field_simp
  ring

theorem launch :
    weights masses = ![4/5,4/5,4/5] ∧
    s.x 0 = ![![-s.initial,0,0],![0,0,0],![s.initial,0,0]] ∧
    s.v 0 = ![![0,-2,0],![0,0,0],![0,2,0]] := by
  refine ⟨by norm_num [weights,masses],?_⟩
  have ha : s.K*((1-s.ecc)⁻¹*s.axis) = 2 := by
    have := s.pos
    have he := s.eccentric.2
    rw [inv_mul_eq_div,← mul_div_assoc,div_eq_iff (sub_pos.mpr he).ne']
    unfold ecc axis
    field_simp
    ring
  have start := s.peri
  rw [one_div] at start
  simp only [x,v,X,V,Ellipse.position,Ellipse.velocity,Ellipse.angle,mul_zero,s.zeroAngle]
  constructor <;> funext i c <;> fin_cases i <;> fin_cases c <;>
    norm_num [unpack,line,Ellipse.shape,Ellipse.tangent,Ellipse.factor,Ellipse.F,Ellipse.H,
      Ellipse.rise,Ellipse.fall,side,turn,orbit,PiLp.smul_apply,PiLp.neg_apply,
      EuclideanSpace.single,PiLp.single_apply] <;> linarith

theorem radius_norm (t : ℝ) : s.radius t = ‖s.X t‖ := by
  rw [radius,← norm_gap]
  change ‖s.X t - 0‖ = _
  rw [sub_zero]

theorem formula (t : ℝ) :
    s.radius t = 1/s.K^2 * (1 - cos (s.orbit.solve (s.K^3*t))*s.ecc) := by
  rw [radius_norm,X,s.orbit.radius one_pos s.pos]
  simp [Ellipse.factor,Ellipse.angle,Ellipse.fall,side,orbit]

theorem bounds (t : ℝ) : s.initial ≤ s.radius t ∧ s.radius t ≤ 2 := by
  have := s.pos
  rw [formula]
  obtain ⟨a,b⟩ := abs_le.mp (abs_cos_le_one (s.orbit.solve (s.K^3*t)))
  constructor
  · rw [← s.peri]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left
      s.eccentric.1.le b) _) (by positivity)
  · rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith [s.low,s.eccentric.2,mul_le_mul_of_nonneg_right a s.eccentric.1.le]

theorem speed (t : ℝ) (i : Body) (c : Fin 3) : |s.v t i c| ≤ 4 := by
  have hv : ‖s.V t‖ ≤ 4 := by
    let u := s.orbit.solve (s.K^3*t)
    have hp := s.orbit.positive u
    have hf : s.K ≤ 4 * s.orbit.factor u := by
      have h : s.K ≤ 4*(1-s.ecc) := by
        unfold ecc
        field_simp
        nlinarith [s.low,s.high,mul_le_mul_of_nonneg_left s.high s.pos.le]
      simp only [Ellipse.factor,Ellipse.fall,side,orbit,smul_eq_mul,mul_zero,zero_add]
      linarith [mul_le_of_le_one_left s.eccentric.1.le (cos_le_one u)]
    simp only [V,Ellipse.velocity,Ellipse.tangent,Ellipse.angle,div_one,norm_smul,
      Real.norm_eq_abs,abs_of_pos s.pos]
    rw [abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr ((mul_le_of_le_one_right s.pos.le
      (s.orbit.basis u).bounds.2.1).trans hf)
  have e := (PiLp.norm_apply_le (s.V t) c).trans hv
  fin_cases i
  · simpa [v,unpack,line,PiLp.neg_apply] using e
  · simp [v,unpack,line]
  · exact e

theorem periodic : Function.Periodic s.radius s.period := by
  intro t
  rw [radius_norm,radius_norm,(s.binary.cycle t).1]

theorem aligned (n : ℕ) (u : ℝ) :
    s.radius ((n+u)*s.period) = s.radius (u*s.period) := by
  rw [add_mul,add_comm,s.periodic.nat_mul n]

private theorem mean (u : ℝ) : s.orbit.mean u = u - sin u*s.ecc := by
  simp [Ellipse.mean,Ellipse.rise,turn,orbit]

theorem far {δ : ℝ} (hd : δ < s.ecc/s.K^2)
    (t : ℝ) (ht : t ∈ Set.Icc (s.period/4) (3*s.period/4)) :
    δ < |s.radius 0 - s.radius t| := by
  have := s.pos
  have eq : s.K^3*s.period = 2*π := mul_div_cancel₀ _ (by positivity)
  have a : π/2 ≤ s.orbit.solve (s.K^3*t) := by
    apply s.orbit.strict.le_iff_le.mp
    rw [s.orbit.solved,mean,sin_pi_div_two]
    linarith [s.eccentric.1,mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ s.K^3 by positivity)]
  have b : s.orbit.solve (s.K^3*t) ≤ π+π/2 := by
    apply s.orbit.strict.le_iff_le.mp
    rw [s.orbit.solved,mean,add_comm π,sin_add_pi,sin_pi_div_two]
    linarith [s.eccentric.1,mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ s.K^3 by positivity)]
  rw [formula,formula,mul_zero,zeroAngle,cos_zero,abs_sub_comm]
  refine hd.trans_le (le_trans ?_ (le_abs_self _))
  rw [← mul_sub,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le a b)
    s.eccentric.1.le]

theorem criterion {h δ : ℝ} (hh : 0 < h) (hd : 0 ≤ δ) (small : δ < s.ecc/s.K^2) :
    Gap s.radius h δ ↔ Irrational (h/s.period) := by
  have cf : Continuous s.radius := by
    rw [funext s.radius_norm]
    exact (continuous_iff_continuousAt.mpr fun t => (s.binary.velocity t).continuousAt).norm
  exact phaseGap_iff cf s.periodic s.duration hh hd (s.far small)

end Scale

def first : Scale := ⟨1,le_rfl,by norm_num⟩
def second : Scale := ⟨√2,by norm_num [Real.le_sqrt],by norm_num⟩

theorem radii : first.initial = 2/5 ∧ second.initial = 1/3 := by
  norm_num [first,second,Scale.initial]

/-- No choice of finite binary states attains uniform local variation
≤ 1/2 on any positive rational mesh, despite exact constant durations. -/
theorem rationalGap (h : ℚ) (hh : 0 < h) : Gap first.radius h (1/2) := by
  apply (first.criterion (h:=h) (δ:=1/2) (by exact_mod_cast hh) (by norm_num)
    (by norm_num [first,Scale.ecc])).mpr
  rw [show first.period = 2*π by norm_num [first,Scale.period]]
  rw [div_eq_mul_inv]
  exact (show Irrational (2*π) by simpa using irrational_pi.natCast_mul (m:=2) (by decide)).inv.ratCast_mul hh.ne'

theorem noCommon {h : ℝ} (hh : 0 < h) :
    Gap first.radius h (1/2) ∨ Gap second.radius h (1/8) := by
  rw [first.criterion hh (by norm_num) (by norm_num [first,Scale.ecc]),
    second.criterion hh (by norm_num) (by norm_num [second,Scale.ecc])]
  by_cases hi : Irrational (h/first.period)
  · exact Or.inl hi
  right
  obtain ⟨q,hq⟩ := not_not.mp hi
  have hq0 : q ≠ 0 := by
    intro e
    rw [e,Rat.cast_zero] at hq
    exact (div_pos hh first.duration).ne hq
  have eq : h/second.period = (q:ℝ)*(2*√2) := by
    rw [hq]
    norm_num [first,second,Scale.period,pow_succ,div_div_eq_mul_div]
    ring
  rw [eq]
  exact (show Irrational (2*√2) by
    simpa using irrational_sqrt_two.natCast_mul (m:=2) (by decide)).ratCast_mul hq0

end ThreeBody.Foundation.EulerClock
