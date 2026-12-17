module

public import ThreeBody.SpatialFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real parameter value one gives the ordinary spatial IVP, including
the two-sided derivatives required at zero by `Solves`. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Filter Topology Set Metric

def part (x : State) : Triple := fun i k => (x i k).re

private def proj (i : Body) (k : Fin 3) : State →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℂ) k).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Body => Fin 3 → ℂ) i)

private def realMap : State →L[ℝ] State :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    Complex.ofRealCLM.comp (Complex.reCLM.comp (proj i k))

private theorem mapped (x : State) : realMap x = lift (part x) := rfl
private theorem onLift (p : Triple) : realMap (lift p) = lift p := by
  rw [mapped]; funext i k; simp [lift,part]

private theorem realPrim {f : ℝ → State} (hc : ContinuousOn f ray)
    (hf : ∀ t ≥ 0, realMap (f t) = f t) {t : ℝ} (ht : 0 ≤ t) :
    realMap (prim f t) = prim f t := by
  rw [prim,← realMap.intervalIntegral_comp_comm (onArc hc le_rfl ht)]
  exact intervalIntegral.integral_congr fun s hs => hf _ (by
    rw [uIcc_of_le ht] at hs; exact hs.1)

theorem lift_prim {f : ℝ → State} (hc : ContinuousOn f ray)
    (hf : ∀ t ≥ 0, lift (part (f t)) = f t) {t : ℝ} (ht : 0 ≤ t) :
    lift (part (prim f t)) = prim f t := realPrim hc hf ht

theorem realRoot (p : Triple) (i j : Body) :
    root (lift p) i j = ↑(separation (p i) (p j)) := by
  have e : quad (lift p) i j = ↑(∑ k, (p j k-p i k)^2) := by
    simp [quad,edge,lift]
  rw [root,e,separation,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  simp [Complex.sqrt]

theorem realForce (a : Input) (p : Triple) :
    a.force (lift p) = lift (accel a.m p) := by
  funext i k
  simp only [Input.force,realRoot,lift,accel,edge,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem one : (1:ℂ) ∈ D := by norm_num [D,mem_ball]

variable {a : Input} {R t : ℝ}
namespace Admits
variable (h : Admits a R)
include h

private theorem realIter (n : ℕ) (ht : 0 ≤ t) :
    realMap (a.iter n 1 t) = a.iter n 1 t := by
  induction n generalizing t with
  | zero => exact map_zero _
  | succ n ih =>
    rw [Input.iter,Input.step,one_smul,map_add,Input.delta,onLift]
    congr 1
    apply realPrim (h.continuous (h.fits n one) 1) _ ht
    intro s hs
    have p : lift (part (a.pos (a.iter n 1) s)) = a.pos (a.iter n 1) s := by
      rw [← mapped,Input.pos,map_add,onLift,map_smul,realPrim (h.fits n one).cont
        (fun _ hx => ih hx) hs]
    rw [Input.pull,one_smul,map_smul,← p,realForce,onLift]

theorem realCorrection (ht : 0 ≤ t) : lift (part (a.correction 1 t)) = a.correction 1 t := by
  have l := h.uniform.tendsto_at (x:=((1:ℂ),t)) ⟨one,ht⟩
  exact tendsto_nhds_unique (realMap.continuous.continuousAt.tendsto.comp l)
    (l.congr' (Eventually.of_forall fun n => (h.realIter n ht).symm))

end Admits

-- A constant extension of the integrand gives the correct derivative
-- at launch. The negative-time extension is not a claimed orbit.
def integral (f : ℝ → State) := prim (fun s => f (max 0 s))

theorem integral_eq (f : ℝ → State) (ht : 0 ≤ t) : integral f t = prim f t := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp only [max_eq_right hs.1]

theorem integral_deriv {f : ℝ → State} (hc : ContinuousOn f ray)
    (ht : 0 ≤ t) (i : Body) (k : Fin 3) :
    HasDerivAt (fun s => part (integral f s) i k) (part (f t) i k) t := by
  have c : Continuous (fun s => f (max 0 s)) :=
    hc.comp_continuous (by fun_prop) (fun _ => le_max_left _ _)
  have d : HasDerivAt (integral f) (f (max 0 t)) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  rw [max_eq_right ht] at d
  exact (Complex.reCLM.comp (proj i k)).hasFDerivAt.comp_hasDerivAt _ d

namespace Input
variable (a : Input)

def position : Path 3 := fun t => (1+5*t) • a.p + part (integral (a.correction 1) t)
def velocity : Path 3 := fun t => a.v + part (integral (a.pull 1 (a.correction 1)) t)

@[simp] theorem position_zero : a.position 0 = a.p := by
  simp [position,integral,prim,show part 0 = 0 by funext i k; simp [part]]

@[simp] theorem velocity_zero : a.velocity 0 = a.v := by
  simp [velocity,integral,prim,show part 0 = 0 by funext i k; simp [part]]

theorem position_eq (ht : 0 ≤ t) :
    a.position t = (1+5*t) • a.p + part (a.displacement t 1) := by
  rw [position,integral_eq _ ht]; rfl

end Input

theorem scaled (p : Triple) {s : ℝ} (hs : 0 < s) (i j : Body) :
    separation ((s⁻¹ • p) i) ((s⁻¹ • p) j) = separation (p i) (p j)/s := by
  simp only [separation,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),div_eq_inv_mul]

namespace Admits
variable (h : Admits a R)
include h

theorem physical (ht : 0 ≤ t) :
    a.pos (a.correction 1) t = lift ((1+5*t)⁻¹ • a.position t) := by
  have e := realPrim (h.valid one).cont (fun _ hs => h.realCorrection hs) ht
  rw [mapped] at e
  rw [Input.pos,a.position_eq ht]
  conv => lhs; rhs; rhs; rw [← e]
  funext i k
  simp only [Input.displacement,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
  have nz : (↑(1+5*t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_inv]
  field_simp
  push_cast
  ring

theorem separation_bound (ht : 0 ≤ t) (i j : Body) (ij : i ≠ j) :
    R/2*(1+5*t) ≤ separation (a.position t i) (a.position t j) := by
  have hr := h.radius
  have m := (h.valid one).near a ht
  have d := (h.safe (m.trans (by linarith)) ij).1
  rw [h.physical ht] at d
  let p := (1+5*t)⁻¹ • a.position t
  have b : (quad (lift p) i j).re = separation (p i) (p j)^2 := by
    have e : quad (lift p) i j = ↑(∑ k, (p j k-p i k)^2) := by simp [quad,edge,lift]
    rw [e,Complex.ofReal_re,separation,Real.sq_sqrt (by positivity)]
  have l : R/2 ≤ separation (p i) (p j) := by
    apply le_of_sq_le_sq _ (show 0 ≤ separation (p i) (p j) from Real.sqrt_nonneg _)
    rw [← b]; nlinarith
  unfold p at l
  rw [scaled _ (by positivity : 0 < 1+5*t)] at l
  exact (le_div_iff₀ (by positivity)).mp l

theorem acceleration (ht : 0 ≤ t) :
    part (a.pull 1 (a.correction 1) t) = accel a.m (a.position t) := by
  rw [Input.pull,one_smul,h.physical ht,realForce]
  funext i k
  simp only [part,Pi.smul_apply,lift,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [accel,scaled _ (by positivity : 0 < 1+5*t),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp
  · have hn : 1+5*t ≠ 0 := by positivity
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv,mul_pow]
    field_simp

theorem solves : Solves a.m ray a.position a.velocity where
  positive := h.positive
  apart t ht i j ij := by
    have := h.radius
    have : 0 ≤ t := ht
    exact lt_of_lt_of_le (by positivity) (h.separation_bound ht i j ij)
  velocity t ht i k := by
    have d := ((Escape.line_deriv 1 5 t).mul_const (a.p i k)).fun_add
      (integral_deriv (h.valid one).cont ht i k)
    apply d.congr_deriv
    rw [h.fixed one ht,Input.step,one_smul,Input.velocity,integral_eq _ ht]
    simp [part,Input.delta,lift]
    ring
  gravity t ht i k := by
    have d := (integral_deriv (h.continuous (h.valid one) 1) ht i k).const_add (a.v i k)
    rw [h.acceleration ht] at d
    exact d

end Admits
end ThreeBody.Spatial
