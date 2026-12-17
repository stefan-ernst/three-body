module
public import ThreeBody.ClippedPrediction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control every normalized edge between independent guard checks.
The last grid cell extends to infinity. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape Escape.Power Set

def clock (t : ℝ) := 1-(Real.sqrt (U t))⁻¹
def node (M j : ℕ) := (((1-(j:ℝ)/M)⁻¹)^2-1)/5

variable {a : Input} {x v : Path 3} {T t r H : ℝ} {M j : ℕ}

theorem clock_node (hj : j < M) : 0 ≤ node M j ∧ clock (node M j) = (j:ℝ)/M := by
  have m : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have l : (j:ℝ)/M < 1 := (div_lt_one m).mpr (by exact_mod_cast hj)
  have p := sub_pos.mpr l
  have e : 1 ≤ (1-(j:ℝ)/M)⁻¹ := by
    rw [one_le_inv₀ p]; linarith [show 0 ≤ (j:ℝ)/M by positivity]
  refine ⟨div_nonneg (sub_nonneg.mpr (one_le_pow₀ e)) (by norm_num),?_⟩
  rw [clock,show U (node M j) = ((1-(j:ℝ)/M)⁻¹)^2 by unfold U node; ring,
    Real.sqrt_sq (by positivity),inv_inv]
  ring

theorem previous (hm : 0 < M) (ht : 0 ≤ t) :
    ∃ j < M, node M j ≤ t ∧ clock t-clock (node M j) ≤ 1/M := by
  have u := Power.up ht
  have m : 0 < (M:ℝ) := by exact_mod_cast hm
  have p := Real.sqrt_pos_of_pos u
  have l : 0 ≤ clock t := sub_nonneg.mpr ((inv_le_one₀ p).mpr
    (Real.one_le_sqrt.mpr (by unfold U; linarith)))
  have z : clock t < 1 := sub_lt_self _ (by positivity)
  let j := ⌊clock t*M⌋₊
  have low : (j:ℝ) ≤ clock t*M := Nat.floor_le (by positivity)
  have high : clock t*M < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < M := by exact_mod_cast low.trans_lt (mul_lt_of_lt_one_left m z)
  obtain ⟨hn,c⟩ := clock_node hj
  refine ⟨j,hj,?_,?_⟩
  · have e : clock (node M j) ≤ clock t := c.le.trans ((div_le_iff₀ m).mpr low)
    unfold clock at e
    by_contra! bad
    have a := Real.sqrt_lt_sqrt u.le (show U t < U (node M j) by unfold U; linarith)
    linarith [one_div_lt_one_div_of_lt p a,one_div (Real.sqrt (U t)),one_div (Real.sqrt (U (node M j)))]
  rw [c,sub_le_iff_le_add,← add_div,le_div_iff₀ m]
  linarith

def LaunchBound (a : Input) (H : ℝ) := ∀ i k, |a.v i k-5*a.p i k| ≤ H

namespace Flight
variable (s : Flight a x v T) (b : Inside a x T H) (l : LaunchBound a H)
include s b l

theorem momentum (ht : t ∈ Icc 0 T) (i k : Body) :
    |U t*v t i k-5*x t i k| ≤ 2*H^3*Real.sqrt (U t) := by
  let f := fun u => U u*v u i k-5*x u i k
  have h := (b t ht).large
  have hp : 0 < H := by linarith
  have d (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun z => f z-f 0) (U u*accel a.m (x u) i k) u := by
    have m : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    apply (((du.fun_mul (s.sol.gravity u m i k)).fun_sub
      ((s.sol.velocity u m i k).const_mul 5)).sub_const (f 0)).congr_deriv
    ring
  have e := growOn ht.1 d (fun u hu =>
    (du.sqrt (Power.up hu.1).ne').const_mul (H^3)) (by simp) (by positivity) (by
      intro u hu
      have up := Power.up hu.1
      have sq := Real.sqrt_pos_of_pos up
      rw [normalize a _ hu.1,abs_mul,abs_of_pos up,abs_div,abs_of_pos (sq_pos_of_pos up)]
      have z := (b u ⟨hu.1,hu.2.trans ht.2⟩).size i k
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right z (sq_nonneg _)) up.le).trans
      rw [show U u*(H^3/U u^2) = H^3*(1/U u) by field_simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ up (by positivity)]
      have w := Real.one_le_sqrt.mpr (show 1 ≤ U u by unfold U; linarith [hu.1])
      nlinarith [Real.sq_sqrt up.le])
  have start : |f 0| ≤ H := by simpa [f,s.pos,s.speed,U] using l i k
  change |f t| ≤ _
  have r := Real.one_le_sqrt.mpr (show 1 ≤ U t by unfold U; linarith [ht.1])
  linarith [abs_sub_abs_le_abs_sub (f t) (f 0),
    le_mul_of_one_le_right (by positivity : 0 ≤ H^3) r,
    pow_le_pow_right₀ h (by decide : 1 ≤ 3)]

theorem variation (hr : 0 ≤ r) (rt : r ≤ t) (ht : t ∈ Icc 0 T) (i j : Body) :
    |gap x t i j-gap x r i j| ≤ 4*(H^3*(clock t-clock r)) := by
  have h := (b t ht).large
  have hp : 0 < H := by linarith
  have dc (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun z => H^3*clock z) (H^3*(5/(2*Real.sqrt (U u))/Real.sqrt (U u)^2)) u := by
    have p := Power.up hu.1
    apply ((((du.sqrt p.ne').fun_inv (Real.sqrt_pos_of_pos p).ne').const_sub 1).const_mul _).congr_deriv
    ring
  have pos (u : ℝ) (hu : u ∈ Icc 0 T) : 0 ≤ H^3*(5/(2*Real.sqrt (U u))/Real.sqrt (U u)^2) :=
    by positivity
  have aux {f g : ℝ → ℝ} (df : ∀ u ∈ Icc 0 T, HasDerivAt f (g u) u)
      (p : ∀ u ∈ Icc 0 T, 0 ≤ g u) : f r ≤ f t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun u hu => (df u hu).continuousAt.continuousWithinAt)
      (fun u hu => (df u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => p u (interior_subset hu)) ⟨hr,rt.trans ht.2⟩ ht rt
  apply change_bound _ _ i j (by linarith [aux dc pos])
  intro m k
  have dy (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun z => normed x z m k) ((U u*v u m k-5*x u m k)/U u^2) u := by
    simp only [normed,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    apply ((s.sol.velocity u hu m k).fun_div du (Power.up hu.1).ne').congr_deriv
    ring
  have e (u : ℝ) (hu : u ∈ Icc 0 T) :
      |(U u*v u m k-5*x u m k)/U u^2| ≤ H^3*(5/(2*Real.sqrt (U u))/Real.sqrt (U u)^2) := by
    have p := Power.up hu.1
    have q := Real.sqrt_pos_of_pos p
    rw [abs_div,abs_of_pos (sq_pos_of_pos p),Real.sq_sqrt p.le]
    apply (div_le_div_of_nonneg_right (s.momentum b l hu m k) (sq_nonneg _)).trans
    field_simp
    nlinarith [Real.sq_sqrt p.le]
  have a := aux (fun u hu => (dc u hu).fun_add (dy u hu))
    (fun u hu => by linarith [abs_le.mp (e u hu)])
  have z := aux (fun u hu => (dc u hu).fun_sub (dy u hu))
    (fun u hu => by linarith [abs_le.mp (e u hu)])
  rw [abs_le]; constructor <;> linarith

end Flight
end ThreeBody.Spatial.Clip
