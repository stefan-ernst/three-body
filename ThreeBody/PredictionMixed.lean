module

public import ThreeBody.PredictionGraphFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73. Differentiate the signed cell ODE in the launch direction.
The time derivative is identified on an open set of physical launches. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set

variable {m : Body → ℚ} {h : ℚ} {R t : ℝ} {x : Z}

def variation (m : Body → ℚ) (h : ℚ) (x u : Z) (s : ℝ) :=
  fderiv ℝ (physicalFlow m h) (s,x) (0,u)

theorem launch_line (u x : Z) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (t,x+r • u)) (0,u) 0 := by
  simpa using (hasDerivAt_const (0:ℝ) t).prodMk
    (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

theorem Room.line (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Icc (0:ℝ) 1)
    (u : Z) :
    HasDerivAt (fun r : ℝ => physicalFlow m h (t,x+r • u)) (variation m h x u t) 0 :=
  ((a.smooth safe ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (launch_line u x t) (by simp)

theorem Room.mixed (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Ioo (0:ℝ) 1)
    (u : Z) :
    ∃ b, HasDerivAt (variation m h x u) b t ∧
      HasDerivAt (fun r : ℝ => physicalField m h (physicalFlow m h (t,x+r • u))) b 0 := by
  let F := physicalFlow m h
  let H := fderiv ℝ (fderiv ℝ F) (t,x)
  have sm : ContDiffAt ℝ 2 F (t,x) := a.smooth safe (Ioo_subset_Icc_self ht)
  have d := ((sm.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have sym : H (0,u) (1,0) = H (1,0) (0,u) :=
    sm.isSymmSndFDerivAt (by simp) _ _
  refine ⟨H (1,0) (0,u),?_,?_⟩
  · have ds := d.comp_hasDerivAt t (f := fun r => (r,x))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact (ds.clm_apply (hasDerivAt_const t (0,u))).congr_deriv (by simp [H])
  · have dr := d.comp_hasDerivAt_of_eq 0 (launch_line u x t) (by simp)
    have e := dr.clm_apply (hasDerivAt_const (0:ℝ) ((1,0) : ℝ × Z))
    have near : Tendsto (fun r : ℝ => x+r • u) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun r : ℝ => x+r • u) by fun_prop).tendsto 0
    apply (e.congr_deriv (show _ = H (1,0) (0,u) by simpa using sym)).congr_of_eventuallyEq
    filter_upwards [near.eventually a.near] with r hr
    exact (hr.rate safe ht).symm

theorem force_graph (m : Body → ℚ) (h : ℚ) (z : Z) (i k : Body) :
    vel (physicalField m h z) i k = (h:ℝ) * accel (fun j => (m j:ℝ)) (pos z) i k := by
  simp only [physicalField,vector,vel,Pi.smul_apply,smul_eq_mul,field,accel,liftState]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  next ne =>
    rw [reciprocal _ _ _ _ ne,inv_pow,div_eq_mul_inv]
    rfl

theorem Room.variational (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Ioo (0:ℝ) 1)
    (u : Z) (i k : Body) :
    HasDerivAt (fun s => pos (variation m h x u s) i k)
      ((h:ℝ) * vel (variation m h x u t) i k) t ∧
    HasDerivAt (fun s => vel (variation m h x u s) i k)
      ((h:ℝ) * LaunchVariation.linear (fun j => (m j:ℝ))
        (pos (physicalFlow m h (t,x))) (pos (variation m h x u t)) i k) t := by
  obtain ⟨b,db,du⟩ := a.mixed safe ht u
  let z := fun r : ℝ => physicalFlow m h (t,x+r • u)
  have dz : HasDerivAt z (variation m h x u t) 0 := a.line safe (Ioo_subset_Icc_self ht) u
  have eq : z 0 = physicalFlow m h (t,x) := by simp [z]
  have reg : Regular (z 0) := by rw [eq]; exact (a.graph safe (Ioo_subset_Icc_self ht)).2
  constructor
  · apply (hasDerivAt_pi.mp db (.inl (.inl (i,k)))).congr_deriv
    exact (hasDerivAt_pi.mp du (.inl (.inl (i,k)))).unique
      ((hasDerivAt_pi.mp dz (.inl (.inr (i,k)))).const_mul (h:ℝ))
  · apply (hasDerivAt_pi.mp db (.inl (.inr (i,k)))).congr_deriv
    have force := LaunchVariation.linear_rate (x := fun r => pos (z r))
      (m := fun j => (m j:ℝ)) (b := pos (variation m h x u t)) reg
      (fun j l => hasDerivAt_pi.mp dz (.inl (.inl (j,l)))) i k
    rw [eq] at force
    apply (hasDerivAt_pi.mp du (.inl (.inr (i,k)))).unique
    exact (force.const_mul (h:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => force_graph m h (z r) i k)

end ThreeBody.PredictionTarget
