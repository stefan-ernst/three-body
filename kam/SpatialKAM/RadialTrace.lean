module

public import SpatialKAM.Quadrupole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two diagonal restrictions of the quadrupole. The Kepler
Jacobian changes the powers 2 and −3 to 3 and −2 respectively;
both new powers have the same quadratic coefficient. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary KAM.Kepler SecularForm Real Set Filter Topology MeasureTheory

def power (inner : Bool) (d : ℝ) := if inner then d^2 else 1/d^3
def radial (inner : Bool) (s : ℝ) :=
  ∫ t in (0:ℝ)..2*π, power inner (planeLength (orbit s t))

def remainder (inner : Bool) (s F : ℝ) :=
  (1 - s^2/4) * cos F ^ 2 *
    (if inner then 3 - ecc s * cos F else (3 - 2 * ecc s * cos F) / jac s F ^ 2)

def rest (inner : Bool) (s : ℝ) := ∫ F in (0:ℝ)..2*π, remainder inner s F

theorem smooth_rest_aux (b : Bool) {s F : ℝ} (hs : |s| < 1) :
    ContDiffAt ℝ 2 (Function.uncurry (remainder b)) (s,F) := by
  have hp : 0 < 1 - s^2/4 := by nlinarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2]
  have he : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => ecc x.1) (s,F) :=
    ((show ContDiffAt ℝ 2 (fun x : ℝ × ℝ => 1 - x.1^2/4) (s,F) by
      fun_prop).sqrt hp.ne').mul contDiffAt_fst
  have hj : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => jac x.1 x.2) (s,F) := by
    simp only [jac]; fun_prop
  cases b
  · refine ContDiffAt.mul ?_ (ContDiffAt.div ?_ (hj.pow 2) (pow_ne_zero _ (jac_pos hs F).ne'))
    all_goals fun_prop
  · change ContDiffAt ℝ 2 (fun x : ℝ × ℝ =>
      (1 - x.1^2/4) * cos x.2 ^ 2 * (3 - ecc x.1 * cos x.2)) (s,F)
    fun_prop

theorem smooth_rest (b : Bool) : ContDiffAt ℝ 2 (rest b) 0 := by
  let U := {s : ℝ | |s| < 1}
  have ho : IsOpen U := isOpen_lt continuous_abs continuous_const
  have hc : ContDiffOn ℝ 2 (Function.uncurry (remainder b)) (U ×ˢ Icc 0 (2*π)) :=
    fun p hp => (smooth_rest_aux b hp.1).contDiffWithinAt
  have h := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume) (f := remainder b)
    (n := 2) ho isCompact_Icc (Subset.refl _) hc isCompact_Icc.measure_lt_top.ne
  unfold rest
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
    ← integral_Icc_eq_integral_Ioc]
  exact h.contDiffAt (ho.mem_nhds (by simp [U]))

theorem radial_eq (b : Bool) {s : ℝ} (hs : |s| < 1) :
    radial b s = 2*π + s^2 * rest b s := by
  let G := fun F => power b (jac s F)
  have hj : Continuous (jac s) := by unfold jac; fun_prop
  have hg : Continuous G := by
    unfold G power
    cases b
    · exact continuous_const.div (hj.pow 3) (fun F => pow_ne_zero _ (jac_pos hs F).ne')
    · exact hj.pow 2
  have hp : Function.Periodic G (2*π) := fun F => by simp [G,jac]
  let c := (if b then (-3:ℝ) else 2) * ecc s
  have he (F : ℝ) : G F * jac s F = (1 + c * cos F) + s^2 * remainder b s F := by
    have h := jac_pos hs F
    have hq : ecc s ^ 2 = (1-s^2/4)*s^2 := by
      rw [ecc,mul_pow,sq_sqrt (by nlinarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2])]
    have e : s^2 * remainder b s F = (ecc s)^2 * cos F ^ 2 *
        (if b then 3 - ecc s * cos F else (3 - 2 * ecc s * cos F) / jac s F ^ 2) := by
      rw [remainder,hq]; ring
    rw [e]
    unfold G c power
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      field_simp
      unfold jac
      ring
    · simp only [ite_true,jac]; ring
  have hr : Continuous (remainder b s) := continuous_iff_continuousAt.mpr fun F =>
    (smooth_rest_aux b (F := F) hs).continuousAt.comp (f := fun F => (s,F))
      (continuousAt_const.prodMk continuousAt_id)
  unfold radial
  simp_rw [radius hs]
  change (∫ t in (0:ℝ)..2*π, G (keplerLong t ![ecc s,0])) = _
  rw [integral_keplerLong_comp (small_ecc hs) hg hp,jac_eq]
  simp_rw [he]
  have hc : Continuous (fun F : ℝ => c * cos F) := by fun_prop
  have h1 : Continuous (fun F => 1 + c * cos F) := by fun_prop
  have h2 : Continuous (fun F => s^2 * remainder b s F) := by fun_prop
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp [rest]

theorem radial_jet (b : Bool) : iteratedDeriv 2 (radial b) 0 = 6*π := by
  have he : radial b =ᶠ[𝓝 0] fun s : ℝ => 2*π + s^2 * rest b s :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))).mono
      fun _ hs => radial_eq b hs
  have hr : rest b 0 = 3*π := by
    have eq (F) : remainder b 0 F = 3 * cos F ^ 2 := by
      cases b <;> simp [remainder,jac,ecc,mul_comm]
    unfold rest
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,integral_cos_pow_period 2 (by decide)]
    norm_num
  have hp : ContDiffAt ℝ 2 (fun s : ℝ => s^2) 0 := by fun_prop
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_const_add (by decide : 0 < 2),
    iteratedDeriv_fun_mul hp (smooth_rest b)]
  norm_num [Finset.sum_range_succ,Nat.descFactorial,Nat.choose,hr]
  ring

end SpatialKAM.RPS.Hierarchy
