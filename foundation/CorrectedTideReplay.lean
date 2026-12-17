module

public import CorrectedTide
public import ThreeBody.SpatialTidalWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational cubic allowance used by `keplercert -cubic` on the
equal-mass family. No additional square root in the numerical checker. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Cubic
open Space.Tidal Space.Tidal.Example Space.Tidal.Scattering Space.Burrau

def Guards (d s : ℝ) : Prop :=
  1 ≤ d ∧ 3/8 + (3/4)/d^2 ≤ s ∧ 0 < (2-s^2)*d^2 ∧
    1/2 < ((2-s^2)*d^2)^2 ∧ (1-(4-s^2)/2)^2 ≤ 9/16

private lemma sample_gap {d : ℝ} (hd : 1 ≤ d) :
    sample.gap (sites (d+2)) = d := by
  rw [sample,full_gap,(sizes _ (by linarith : 0 < d+2)).2]; ring

/-- The rational comparisons in the physical Go request imply the
launch hypotheses and the exact ellipse coefficients used by replay. -/
theorem replay_launch {d s : ℝ} (testOK : Guards d s) :
    Launch sample (sites (d+2)) (velocities s) ∧
    K Example.equal (sites (d+2)) (velocities s) = Real.sqrt (4-s^2) ∧
    P Example.equal (sites (d+2)) (velocities s) = 0 ∧
    C Example.equal (sites (d+2)) (velocities s) = 1-(4-s^2)/2 := by
  obtain ⟨hd,spin,mpos,bind,ecc⟩ := testOK
  have pd : 0 < d := by linarith
  have p : 0 < d+2 := by linarith
  have gap := sample_gap hd
  have ps : 0 ≤ s := le_trans (by positivity) spin
  have g : gm Example.equal = 2 := by norm_num [gm,Example.equal]
  have k : K Example.equal (sites (d+2)) (velocities s) = Real.sqrt (4-s^2) := by
    rw [K,root,g,(sizes _ p).1,(velocity s).1]
    norm_num [Space.norm3,Seven.vector]
  have a : P Example.equal (sites (d+2)) (velocities s) = 0 := by
    rw [P,eccS,(position _).1,(velocity s).1]
    norm_num [Space.dot3,Seven.vector]
  have c : C Example.equal (sites (d+2)) (velocities s) = 1-(4-s^2)/2 := by
    change 1 - K Example.equal (sites (d+2)) (velocities s)^2 * ‖pair (sites (d+2))‖/gm Example.equal = _
    have ep : 0 < 2-s^2 := pos_of_mul_pos_left mpos (sq_nonneg _)
    rw [k,Real.sq_sqrt (by linarith),(sizes _ p).1,g,mul_one]
  refine ⟨⟨?_,?_,gap.symm ▸ hd,by rw [a,c]; simpa using ecc⟩,k,a,c⟩
  · constructor <;> norm_num [sample,test,Example.equal,gm,Bounds.minimum,Space.Flyout.floorRadius]
  have hv := speed_eq s p
  refine ⟨by rw [gap]; exact pd,by rw [hv]; norm_num,?_,?_,?_⟩
  · rw [Bounds.surplus,hv,gap]
    norm_num [Masses.total,sample,test,Example.equal]
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 6) hd]
  · have m : Real.sqrt 2 < 2*((2-s^2)*d^2) := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith
    rw [Bounds.tail,gap,specific_eq _ p]
    norm_num [sample,test,gm,Example.equal,Bounds.work,Bounds.cap]
    field_simp
    linarith
  · rw [Bounds.tail,gap,spin_eq _ ps]
    norm_num [sample,test,Example.equal,Bounds.torque]
    field_simp at spin ⊢
    linarith

theorem replay_budget {d s t : ℝ} (hd : 8 ≤ d) (ht : 0 ≤ t)
    (h : Launch sample (sites (d+2)) (velocities s)) :
    budget sample (sites (d+2)) (velocities s) t ≤ (256+117504*t)/d^3 := by
  have gap := sample_gap (by linarith : 1 ≤ d)
  have outer : ‖Space.Flyout.offset Example.equal (velocities s)‖ = 5 := by
    rw [(velocity s).2]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [Space.norm3,Seven.vector]
  have g : gm Example.equal = 2 := by norm_num [gm,Example.equal]
  have k : K Example.equal (sites (d+2)) (velocities s) ≤ 2 := by
    rw [K,root,g,(sizes _ (by linarith : 0 < d+2)).1]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [sq_nonneg ‖pair (velocities s)‖]⟩
  have a : strength sample * (2+3*outerCap sample (sites (d+2)) (velocities s)/(2*sample.v)) ≤ 64 := by
    rw [outerCap,gap,outer]
    norm_num [strength,sample,test,Example.equal,Masses.total,Space.Flyout.left,Space.Flyout.right]
    have i : 3/(4*d) ≤ 1/8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have e : allowance sample (sites (d+2)) (velocities s) ≤ 1/8 := by
    rw [allowance,gap,div_le_iff₀ (pow_pos (by linarith : 0 < d) 3)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hd 3]
  have m := budget_le h (A:=64) (B:=17/8) ht a (by linarith)
  norm_num [gap,g] at m
  exact m.trans_eq (by ring)

end ThreeBody.Foundation.Survivor.Cubic
