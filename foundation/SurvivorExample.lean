module

public import Survivor
public import ThreeBody.SpatialTidalWitness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational, spatial, equal-mass launch. Two integer observation
dates and two angle certificates, with no orbit integration. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Demo
open Space.Tidal Space.Tidal.Example Space.Tidal.Scattering Space.Burrau Real Set

def R : ℝ := 2^32+2
def Q := sites R
def V := velocities (6/5)
theorem pos : 0 < R := by norm_num [R]
theorem gap : sample.gap Q = 2^32 := by
  rw [sample,Q,full_gap,(sizes R pos).2]
  norm_num [R]

theorem scale : K Example.equal Q V = 8/5 := by
  rw [K,root,Q,V,(sizes R pos).1,(velocity _).1]
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num [gm,Example.equal,Space.norm3,Seven.vector])
    (by norm_num)).mpr
  norm_num [gm,Example.equal,Space.norm3,Seven.vector]

theorem sine : P Example.equal Q V = 0 := by
  rw [P,eccS,Q,V,(position R).1,(velocity _).1]
  norm_num [Space.dot3,Seven.vector]

theorem cosine : C Example.equal Q V = -(7/25) := by
  change 1 - K Example.equal Q V^2 * ‖pair (sites R)‖/gm Example.equal = _
  rw [scale,(sizes R pos).1]
  norm_num [gm,Example.equal]

theorem launch : Launch sample Q V := by
  refine ⟨?_,?_,by rw [gap]; norm_num,by rw [sine,cosine]; norm_num⟩
  · constructor <;> norm_num [sample,test,Example.equal,gm,Bounds.minimum,Space.Flyout.floorRadius]
  have hv : Space.Flyout.speed Example.equal Q V = 5 := speed_eq (6/5) pos
  refine ⟨by rw [gap]; norm_num,by rw [hv]; norm_num,?_,?_,?_⟩
  · rw [Bounds.surplus,hv,gap]
    norm_num [Masses.total,sample,test,Example.equal]
  · rw [Bounds.tail,gap,Q,V,specific_eq _ pos]
    norm_num [sample,test,gm,Example.equal,Bounds.work,Bounds.cap]
    linarith [show √(2:ℝ) ≤ 2 from Real.sqrt_le_iff.mpr (by norm_num)]
  · rw [Bounds.tail,gap,Q,V,spin_eq _ (by norm_num)]
    norm_num [sample,test,Example.equal,Bounds.torque]

theorem apsis {D f} (H : Space.MaximalFlight Example.equal Q V D f) {t : ℝ}
    (ht : 0 ≤ t) (top : t ≤ 16000000000) (n : ℕ)
    (near : |n*π - 256/125*t| ≤ 1/50000) :
    |‖pair (f t)‖ - 25/32*(1+7/25*(-1:ℝ)^n)| ≤ 1/2048 := by
  have h := launch.certify H ht (n*π)
  have p : launch.ellipse.p = 0 := sine
  have q : launch.ellipse.q = -(7/25) := cosine
  have g : gm Example.equal = 2 := by norm_num [gm,Example.equal]
  have val : launch.value (n*π) = 25/32*(1+7/25*(-1:ℝ)^n) := by
    rw [Launch.value,scale,g,Ellipse.factor,Ellipse.fall,side,p,q,
      sin_nat_mul_pi,cos_nat_mul_pi,smul_eq_mul,smul_eq_mul]
    ring
  have res : launch.ellipse.mean (n*π)-Launch.target Example.equal Q V t = n*π-256/125*t := by
    rw [Launch.target,rate,scale,g,sine,Ellipse.mean,Ellipse.rise,Scattering.turn,p,sin_nat_mul_pi,
      smul_eq_mul,smul_eq_mul]
    ring
  rw [val,res,Launch.budget,δ,gap] at h
  linarith only [h,near,top]

theorem jump : ∃ D f, Space.MaximalFlight Example.equal Q V D f ∧ Ici 0 ⊆ D ∧
    |‖pair (f 15339865081)‖ - 1| ≤ 1/2048 ∧
    |‖pair (f 15340227734)‖ - 9/16| ≤ 1/2048 := by
  obtain ⟨D,f,H,w⟩ := launch.check.exists
  refine ⟨D,f,H,w.domain,?_,?_⟩
  · have h := apsis H (t:=15339865081) (by norm_num) (by norm_num) 10000037290
      (by norm_num; rw [abs_le]; constructor <;> linarith [pi_gt_d20,pi_lt_d20])
    rw [Even.neg_one_pow (by exact ⟨5000018645,by decide⟩ : Even 10000037290)] at h
    norm_num at h
    exact h
  · have h := apsis H (t:=15340227734) (by norm_num) (by norm_num) 10000273703
      (by norm_num; rw [abs_le]; constructor <;> linarith [pi_gt_d20,pi_lt_d20])
    rw [Odd.neg_one_pow (by exact ⟨5000136851,by decide⟩ : Odd 10000273703)] at h
    norm_num at h
    exact h

end ThreeBody.Foundation.Survivor.Demo
