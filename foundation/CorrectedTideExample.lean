module

public import CorrectedTide
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A noncoplanar launch. The outer body leaves along the second axis;
the binary starts in the first/third plane. Both apsis certificates use
the same initial ellipse and integer physical dates. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Cubic.Demo
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Real Set
open Seven (vector)

def mass : Masses := ⟨1,1/2,1/2,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def bounds : Bounds mass :=
  ⟨2,1/2,1,1/2,by norm_num,by norm_num [Flyout.left,mass],
    by norm_num [Flyout.right,mass],by norm_num,by norm_num⟩

def Q : Triple3 := (vector 0 (2^20+1) 0,vector (-1/2) 0 0,vector (1/2) 0 0)
def V : Triple3 := (vector 0 2 0,vector 0 0 (-17/50),vector 0 0 (17/50))

theorem position : pair Q = vector 1 0 0 ∧ Flyout.offset mass Q = vector 0 (2^20+1) 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [Q,pair,Flyout.offset,Flyout.right,mass,vector]

theorem velocity : pair V = vector 0 0 (17/25) ∧ Flyout.offset mass V = vector 0 2 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [V,pair,Flyout.offset,Flyout.right,mass,vector]

theorem radii : ‖pair Q‖ = 1 ∧ ‖Flyout.offset mass Q‖ = 2^20+1 ∧
    ‖Flyout.offset mass V‖ = 2 := by
  rw [position.1,position.2,velocity.2]
  refine ⟨?_,?_,?_⟩ <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <;>
    norm_num [norm3,vector]

theorem gap : bounds.gap Q = 2^20 := by
  rw [Bounds.gap,radii.2.1]
  norm_num [bounds]

theorem gravity : gm mass = 1 := by norm_num [gm,mass]

theorem root_eq : K mass Q V = 31/25 := by
  rw [K,root,radii.1,velocity.1,gravity]
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num [norm3,vector]) (by norm_num)).mpr
  norm_num [norm3,vector]

theorem sine : P mass Q V = 0 := by
  rw [P,eccS,position.1,velocity.1]
  norm_num [dot3,vector]

theorem cosine : C mass Q V = -(336/625) := by
  change 1 - K mass Q V^2 * ‖pair Q‖/gm mass = _
  rw [root_eq,radii.1,gravity]
  norm_num

theorem launch : Launch bounds Q V := by
  refine ⟨?_,?_,by rw [gap]; norm_num,by rw [sine,cosine]; norm_num⟩
  · constructor <;> norm_num [bounds,mass,gm,Bounds.minimum,Flyout.floorRadius]
  have hv : Flyout.speed mass Q V = 2 := by
    rw [Flyout.speed,Early.outward,radii.2.1,position.2,velocity.2]
    norm_num [dot3,vector]
  refine ⟨by rw [gap]; norm_num,by rw [hv]; norm_num,?_,?_,?_⟩
  · rw [Bounds.surplus,hv,gap]
    norm_num [Masses.total,bounds,mass]
  · rw [Bounds.tail,gap,specific,radii.1,velocity.1,gravity]
    norm_num [norm3,vector,bounds,gm,mass,Bounds.work,Bounds.cap]
  · have hj : ‖Tidal.spin Q V‖ = 17/25 := by
      rw [Tidal.spin,position.1,velocity.1]
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      norm_num [norm3,moment,vector]
    rw [Bounds.tail,gap,hj]
    norm_num [bounds,mass,Bounds.torque]

theorem energy_budget : allowance bounds Q V = (20+12/2^20)/(2^20)^3 := by
  rw [allowance,outerCap,gap,radii.2.2]
  norm_num [strength,bounds,Flyout.left,Flyout.right,mass,Masses.total]

theorem cubic {t : ℝ} (ht : 0 ≤ t) :
    budget bounds Q V t ≤ (92+27648*t)/(2^20)^3 := by
  have e := budget_le launch (A:=23) (B:=2) ht (by
    rw [outerCap,gap,radii.2.2]
    norm_num [strength,bounds,Flyout.left,Flyout.right,mass,Masses.total])
    (by rw [root_eq,energy_budget]; norm_num)
  norm_num [gravity,gap] at e ⊢
  exact e

theorem apsis {D f} (H : MaximalFlight mass Q V D f) {t : ℝ}
    (ht : 0 ≤ t) (top : t ≤ 57000000000) (n : ℕ)
    (near : |n*π - 29791/15625*t| ≤ 1/1000000) :
    |‖pair (f t)‖ - 625/961*(1+336/625*(-1:ℝ)^n)| ≤ 7/5000 := by
  have h := certify launch H ht (n*π)
  have p : launch.ellipse.p = 0 := sine
  have q : launch.ellipse.q = -(336/625) := cosine
  have val : launch.value (n*π) = 625/961*(1+336/625*(-1:ℝ)^n) := by
    rw [Launch.value,root_eq,gravity,Ellipse.factor,Ellipse.fall,side,p,q,
      sin_nat_mul_pi,cos_nat_mul_pi,smul_eq_mul,smul_eq_mul]
    ring
  have res : launch.ellipse.mean (n*π)-Launch.target mass Q V t = n*π-29791/15625*t := by
    rw [Launch.target,rate,root_eq,gravity,sine,Ellipse.mean,Ellipse.rise,Scattering.turn,p,
      sin_nat_mul_pi,smul_eq_mul,smul_eq_mul]
    ring
  rw [val,res,gravity] at h
  linarith only [h,cubic ht,near,top]

theorem dates {D f} (H : MaximalFlight mass Q V D f) :
    |‖pair (f 56615883152)‖ - 289/961| ≤ 7/5000 ∧
    |‖pair (f 56617990479)‖ - 1| ≤ 7/5000 := by
  constructor
  · have h := apsis H (t:=56615883152) (by norm_num) (by norm_num) 34360024835
      (by norm_num; rw [abs_le]; constructor <;> linarith [pi_gt_d20,pi_lt_d20])
    rw [Odd.neg_one_pow (by exact ⟨17180012417,by decide⟩ : Odd 34360024835)] at h
    norm_num at h
    exact h
  · have h := apsis H (t:=56617990479) (by norm_num) (by norm_num) 34361303766
      (by norm_num; rw [abs_le]; constructor <;> linarith [pi_gt_d20,pi_lt_d20])
    rw [Even.neg_one_pow (by exact ⟨17180651883,by decide⟩ : Even 34361303766)] at h
    norm_num at h
    exact h

theorem jump : ∃ D f, MaximalFlight mass Q V D f ∧ Ici 0 ⊆ D ∧
    |‖pair (f 56615883152)‖ - 289/961| ≤ 7/5000 ∧
    |‖pair (f 56617990479)‖ - 1| ≤ 7/5000 ∧
    ‖pair (f 56615883152)‖ + 69/100 < ‖pair (f 56617990479)‖ := by
  obtain ⟨D,f,H,w⟩ := launch.check.exists
  obtain ⟨a,b⟩ := dates H
  exact ⟨D,f,H,w.domain,a,b,by linarith only [abs_le.mp a,abs_le.mp b]⟩

/-- TB-51's allowance alone exceeds the entire binary diameter at each date. -/
theorem quadratic :
    2800 < Launch.budget bounds Q 56615883152 ∧
    2800 < Launch.budget bounds Q 56617990479 := by
  norm_num [Launch.budget,δ,gap]

end ThreeBody.Foundation.Survivor.Cubic.Demo
