module

public import ThreeBody.ReturnVariations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Koenigs iteration in five complex variables for a
scalar half derivative. The normalized increments form a normally
converging series with a quadratic bound at the origin. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Koenigs
open PredictionTarget Filter Topology Metric Set

variable {f : CTrack → CTrack} {r B : ℝ}

structure Small (f : CTrack → CTrack) (r B : ℝ) : Prop where
  pos : 0 < r
  cost : 0 ≤ B
  hol : AnalyticOnNhd ℂ f (closedBall 0 r)
  step : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ 3/5 * ‖z‖
  error : ∀ z, ‖z‖ ≤ r → ‖(2:ℂ) • f z - z‖ ≤ B * ‖z‖^2

theorem small (h : AnalyticAt ℂ f 0) (zero : f 0 = 0)
    (d : ∀ z, fderiv ℂ f 0 z = (2:ℂ)⁻¹ • z) : ∃ r B, Small f r B := by
  have low : ‖f 0‖ < 1 := by simp [zero]
  obtain ⟨R,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_analyticAt.and (h.continuousAt.norm.eventually (gt_mem_nhds low)))
  let s := R/2
  have hs : 0 < s := by unfold s; positivity
  have info (z) (hz : z ∈ closedBall (0:CTrack) s) : AnalyticAt ℂ f z ∧ ‖f z‖ < 1 :=
    sub (closedBall_subset_ball (show s < R by unfold s; linarith) hz)
  let C := 2*s⁻¹^2
  have cp : 0 < C := by unfold C; positivity
  let r := min (s/2) ((1/10)/C)
  have tail (z : CTrack) (hz : ‖z‖ ≤ r) :
      ‖f z - (2:ℂ)⁻¹ • z‖ ≤ C * ‖z‖^2 := by
    by_cases e : z = 0
    · simp [e,zero]
    have est := quadratic_tail hs zero_le_one (fun w hw => (info w hw).1)
      (fun w hw => (info w hw).2.le) (v := z) (div_pos (norm_pos_iff.mpr e) hs)
      ((div_le_iff₀ hs).mpr (by linarith [(le_min_iff.mp hz).1]))
      (by rw [div_mul_cancel₀ _ hs.ne'])
    rw [zero_add,zero,sub_zero,d,div_eq_mul_inv] at est
    exact est.trans_eq (by unfold C; ring)
  refine ⟨r,2*C,by unfold r; positivity,by positivity,fun z hz => (info z
    (closedBall_subset_closedBall ((min_le_left ..).trans (half_le_self hs.le)) hz)).1,?_,?_⟩
  · intro z hz
    have small := (le_div_iff₀ cp).mp (le_min_iff.mp hz).2
    have est := norm_le_norm_sub_add (f z) ((2:ℂ)⁻¹ • z)
    rw [norm_smul,norm_inv,Complex.norm_ofNat] at est
    nlinarith [tail z hz,mul_le_mul_of_nonneg_right small (norm_nonneg z)]
  intro z hz
  rw [show (2:ℂ) • f z - z = (2:ℂ) • (f z - (2:ℂ)⁻¹ • z) by
    rw [smul_sub,smul_inv_smul₀ two_ne_zero],norm_smul,Complex.norm_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail z hz) (by norm_num)

def scaled (f : CTrack → CTrack) (n : ℕ) (z : CTrack) := (2:ℂ)^n • f^[n] z
def inc (f : CTrack → CTrack) (n : ℕ) (z : CTrack) := scaled f (n+1) z - scaled f n z
def coord (f : CTrack → CTrack) (z : CTrack) := z + ∑' n, inc f n z

namespace Small
variable (a : Small f r B)
include a

theorem iterate {z : CTrack} (hz : ‖z‖ ≤ r) (n : ℕ) :
    AnalyticAt ℂ f^[n] z ∧ ‖f^[n] z‖ ≤ (3/5:ℝ)^n * ‖z‖ ∧ ‖f^[n] z‖ ≤ r := by
  induction n with
  | zero => exact ⟨analyticAt_id,by simp,hz⟩
  | succ n ih =>
    have h := a.hol _ (mem_closedBall_zero_iff.mpr ih.2.2)
    have le := a.step _ ih.2.2
    rw [Function.iterate_succ']
    refine ⟨h.comp ih.1,?_,?_⟩
    · rw [Function.comp_apply,pow_succ',mul_assoc]
      exact le.trans (mul_le_mul_of_nonneg_left ih.2.1 (by norm_num))
    · exact le.trans ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ih.2.2)

theorem bound {z : CTrack} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖inc f n z‖ ≤ (18/25:ℝ)^n * (B * ‖z‖^2) := by
  have h := a.iterate hz n
  rw [inc,scaled,scaled,Function.iterate_succ_apply',pow_succ,mul_smul,← smul_sub,
    norm_smul,norm_pow,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (a.error _ h.2.2) (by positivity : 0 ≤ (2:ℝ)^n)).trans
  have hb := a.cost
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h.2.1 2) hb) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq
  rw [show (18/25:ℝ) = 2*(3/5)^2 by norm_num,mul_pow 2 _ n,← pow_mul,Nat.mul_comm,pow_mul]
  ring

theorem series {z : CTrack} (hz : ‖z‖ ≤ r) : Summable (fun n => inc f n z) :=
  ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 18/25) (by norm_num)).mul_right
    (B * ‖z‖^2)).of_norm_bounded (a.bound hz)

theorem limit {z : CTrack} (hz : ‖z‖ ≤ r) :
    Tendsto (fun n => scaled f n z) atTop (𝓝 (coord f z)) := by
  have lim := (a.series hz).hasSum.tendsto_sum_nat
  have eq (k : ℕ) : ∑ i ∈ Finset.range k, inc f i z = scaled f k z - z := by
    simpa only [inc,scaled,pow_zero,one_smul,Function.iterate_zero_apply] using
      Finset.sum_range_sub (fun n => scaled f n z) k
  simp only [eq] at lim
  simpa only [sub_add_cancel,coord,add_comm (∑' n, inc f n z)] using! lim.add_const z

theorem error_sum {z : CTrack} (hz : ‖z‖ ≤ r) :
    ‖coord f z - z‖ ≤ 4*B * ‖z‖^2 := by
  rw [coord,add_sub_cancel_left]
  have geo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 18/25) (by norm_num)
  have major := geo.summable.mul_right (B * ‖z‖^2)
  have abs := major.of_nonneg_of_le (fun _ => norm_nonneg _) (a.bound hz)
  apply (norm_tsum_le_tsum_norm abs).trans ((abs.tsum_le_tsum (a.bound hz) major).trans ?_)
  rw [(geo.mul_right _).tsum_eq]
  have hb := a.cost
  nlinarith [mul_nonneg hb (sq_nonneg ‖z‖)]

theorem analytic : AnalyticAt ℂ (coord f) 0 := by
  have hr := a.pos
  have hb := a.cost
  let g (z : CTrack) := ∑' n, inc f n ((r:ℂ) • z)
  have hol : AnalyticAt ℂ g 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    have small (z : CTrack) (hz : z ∈ closedBall 0 1) : ‖(r:ℂ) • z‖ ≤ r := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)
    have eq : (fun z => ∑' n, inc f n ((r:ℂ) • z) i) =ᶠ[𝓝 0] fun z => g z i := by
      filter_upwards [closedBall_mem_nhds (0:CTrack) zero_lt_one] with z hz
      let P : CTrack →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact ((a.series (small z hz)).hasSum.map P P.continuous).tsum_eq
    refine AnalyticAt.congr ?_ eq
    apply analytic_series (f := fun n z => inc f n ((r:ℂ) • z) i)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 18/25) (by norm_num)).mul_right
        (B * r^2)) (fun _ => by positivity)
    · intro n z hz
      have it (j) : AnalyticAt ℂ (scaled f j) ((r:ℂ) • z) :=
        by unfold scaled; exact analyticAt_const.fun_smul (a.iterate (small z hz) j).1
      exact (analyticAt_pi_iff.mp ((it (n+1)).sub (it n)) i).comp
        (f := fun w => (r:ℂ) • w) (by fun_prop)
    · intro n z hz
      apply (norm_le_pi_norm _ _).trans
      apply (a.bound (small z hz) n).trans
      gcongr
      exact small z hz
  have inv : AnalyticAt ℂ (fun z : CTrack => (r:ℂ)⁻¹ • z) 0 := by fun_prop
  have atZero : AnalyticAt ℂ g ((r:ℂ)⁻¹ • (0:CTrack)) := by simpa using hol
  have res := analyticAt_id.add (atZero.comp (f := fun z => (r:ℂ)⁻¹ • z) inv)
  simpa only [Function.comp_def,g,smul_inv_smul₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')]
    using! res

theorem zero : coord f 0 = 0 := by
  simpa using a.error_sum (z := 0) (by simpa using a.pos.le)

theorem derivative : HasFDerivAt (coord f) (ContinuousLinearMap.id ℂ CTrack) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (4*B) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < 2))
  filter_upwards [closedBall_mem_nhds (0:CTrack) a.pos] with z hz
  simpa [a.zero] using a.error_sum (mem_closedBall_zero_iff.mp hz)

theorem scale {z : CTrack} (hz : ‖z‖ ≤ r) : coord f z = (2:ℂ) • coord f (f z) := by
  have next := (a.iterate hz 1).2.2
  apply tendsto_nhds_unique_of_eventuallyEq ((a.limit hz).comp (tendsto_add_atTop_nat 1))
    (tendsto_const_nhds.smul (a.limit (z := f z) next))
  exact Eventually.of_forall fun n => by
    change scaled f (n+1) z = (2:ℂ) • scaled f n (f z)
    rw [scaled,scaled,Function.iterate_succ_apply,pow_succ',mul_smul]

end Small
end ThreeBody.ReturnRows.Koenigs
