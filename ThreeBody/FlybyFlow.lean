module
public import ThreeBody.Flyby
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterate corrections to the actual free velocities. No smallness
of V−5P is needed. The whole half-line is one contraction domain. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape Escape.Coupling Escape.Power Filter Set Topology Metric

abbrev Curve := ℝ → State
def point (a : Input) (u : Curve) (t : ℝ) : Triple :=
  fun i k => line a t i k + part (prim u t) i k / U t

def pull (a : Input) (u : Curve) (t : ℝ) : State :=
  (U t ^ 2)⁻¹ • lift (accel a.m (point a u t))

def iterate (a : Input) : ℕ → Curve
  | 0 => fun _ => 0
  | n+1 => prim (pull a (iterate a n))

def correction (a : Input) (t : ℝ) := limUnder atTop fun n => iterate a n t

variable {a : Input} {R B t b : ℝ} {u v : Curve}

theorem point_cont (a : Input) (hu : ContinuousOn u ray) :
    ContinuousOn (point a u) ray := by
  have c : ContinuousOn U ray := by unfold U; fun_prop
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => ?_
  have v := continuousOn_pi.mp (continuousOn_pi.mp (prim_cont hu) i) k
  exact ((show ContinuousOn (fun t => a.p i k + t*a.v i k) ray by fun_prop).div c
    (fun _ hs => (Power.up hs).ne')).add
    ((Complex.continuous_re.comp_continuousOn v).div c (fun _ hs => (Power.up hs).ne'))

theorem offset (a : Input) (hb : 0 ≤ b) (d : ∀ s ≥ 0, ‖u s‖ ≤ b) (ht : 0 ≤ t) :
    ‖lift (point a u t)-lift (line a t)‖ ≤ b/5 := by
  apply Cert.lift_bound (by positivity)
  intro i k
  rw [point,add_sub_cancel_left,abs_div,abs_of_pos (Power.up ht),div_le_iff₀ (Power.up ht)]
  apply ((Complex.abs_re_le_norm _).trans ((entry _ i k).trans (primitive_bound d ht))).trans
  unfold U
  linarith

theorem near (a : Input) (hu : Fits R u) (ht : 0 ≤ t) :
    ‖lift (point a u t)-lift (line a t)‖ ≤ R/80 :=
  (offset a ((norm_nonneg _).trans (hu.bound t ht)) hu.bound ht).trans_eq (by ring)

theorem prim_diff (hu : ContinuousOn u ray) (hv : ContinuousOn v ray) (ht : 0 ≤ t) :
    prim u t - prim v t = prim (fun s => u s-v s) t :=
  (intervalIntegral.integral_sub (onArc hu le_rfl ht) (onArc hv le_rfl ht)).symm

theorem point_diff (a : Input) (hu : ContinuousOn u ray) (hv : ContinuousOn v ray)
    (hb : 0 ≤ b) (d : ∀ s ≥ 0, ‖u s-v s‖ ≤ b) (ht : 0 ≤ t) :
    ‖lift (point a u t)-lift (point a v t)‖ ≤ b/5 := by
  have e : lift (point a u t)-lift (point a v t) =
      lift (point a (fun s => u s-v s) t)-lift (line a t) := by
    funext i k
    simp only [lift,point,part,Pi.sub_apply,← prim_diff hu hv ht,Complex.sub_re]
    push_cast
    ring
  rw [e]
  exact offset a hb d ht

namespace Corridor
variable (h : Corridor a R B)
include h

theorem regular (hu : Fits R u) : ContinuousOn (pull a u) ray := by
  have r := h.radius
  have c : ContinuousOn (fun t => lift (point a u t)) ray := by
    have := point_cont a hu.cont
    unfold lift
    fun_prop
  have f : ContinuousOn (fun t => lift (accel a.m (point a u t))) ray := by
    intro s hs
    simp only [← realForce a]
    exact ContinuousAt.comp_continuousWithinAt (f:=fun t => lift (point a u t)) (g:=a.force)
      ((h.atLine hs).diff ((near a hu hs).trans (by linarith))).continuousAt (c s hs)
  have cu : ContinuousOn (fun t => U t ^ 2) ray := by unfold U; fun_prop
  exact (cu.inv₀ (fun _ hs => pow_ne_zero _ (Power.up hs).ne')).smul f

theorem impulse (hu : Fits R u) (ht : 0 ≤ t) : ‖prim (pull a u) t‖ ≤ R/80 := by
  have r := h.radius
  apply impulse_le (k:=5) (by norm_num) (by positivity) _ ht
  intro s hs
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Power.up hs))),
    ← div_eq_inv_mul,← realForce a]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact ((h.atLine hs).bound ((near a hu hs).trans (by linarith))).trans (by linarith)

theorem step (hu : Fits R u) : Fits R (prim (pull a u)) :=
  ⟨prim_cont (h.regular hu),fun _ ht => (h.impulse hu ht).trans (by linarith [h.radius])⟩

theorem fits (n : ℕ) : Fits R (iterate a n) := by
  have := h.radius
  induction n with
  | zero => exact ⟨continuousOn_const,fun _ _ => by simp [iterate]; positivity⟩
  | succ n ih => exact h.step ih

theorem force_diff (hu : Fits R u) (hv : Fits R v) (hb : 0 ≤ b)
    (d : ∀ s ≥ 0, ‖u s-v s‖ ≤ b) (ht : 0 ≤ t) :
    ‖lift (accel a.m (point a u t))-lift (accel a.m (point a v t))‖ ≤ b := by
  rw [← realForce a,← realForce a]
  exact ((h.atLine ht).lip (near a hu ht) (near a hv ht)).trans
    (by linarith [point_diff a hu.cont hv.cont hb d ht])

theorem contract (hu : Fits R u) (hv : Fits R v) (hb : 0 ≤ b)
    (d : ∀ s ≥ 0, ‖u s-v s‖ ≤ b) (ht : 0 ≤ t) :
    ‖prim (pull a u) t-prim (pull a v) t‖ ≤ b/2 := by
  rw [prim_diff (h.regular hu) (h.regular hv) ht]
  apply impulse_le (k:=5) (by norm_num) (by positivity) _ ht
  intro s hs
  rw [pull,pull,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Power.up hs))),← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [h.force_diff hu hv hb d hs]

private theorem close (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) (ht : 0 ≤ t) :
    ‖iterate a m t-iterate a n t‖ ≤ R*(1/2)^k := by
  have := h.radius
  induction k generalizing m n t with
  | zero =>
    rw [pow_zero,mul_one]
    exact (norm_sub_le _ _).trans (by linarith [(h.fits m).bound t ht,(h.fits n).bound t ht])
  | succ k ih =>
    cases m <;> cases n <;> try omega
    rename_i m n
    exact (h.contract (h.fits m) (h.fits n) (b:=R*(1/2)^k) (by positivity)
      (fun _ hs => ih m n (by omega) (by omega) hs) ht).trans_eq (by rw [pow_succ]; ring)

omit h in
private theorem decay (R : ℝ) : Tendsto (fun k : ℕ => R*(1/2)^k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R

theorem uniform : TendstoUniformlyOn (iterate a) (correction a) atTop ray := by
  apply uniform_limit
  rw [uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := ((decay R).eventually (gt_mem_nhds hε)).exists
  refine ⟨k,fun m hm n hn s hs => ?_⟩
  rw [dist_eq_norm]
  exact (h.close k m n hm hn hs).trans_lt hk

theorem valid : Fits R (correction a) :=
  ⟨h.uniform.continuousOn (Eventually.of_forall fun n => (h.fits n).cont).frequently,
   fun _ ht => le_of_tendsto (h.uniform.tendsto_at ht).norm
    (Eventually.of_forall fun n => (h.fits n).bound _ ht)⟩

theorem fixed (ht : 0 ≤ t) :
    correction a t = prim (pull a (correction a)) t := by
  have := h.radius
  have d (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : ‖iterate a k s-correction a s‖ ≤ R*(1/2)^k :=
    le_of_tendsto ((tendsto_const_nhds (x:=iterate a k s)).sub
      (h.uniform.tendsto_at hs)).norm
      ((eventually_ge_atTop k).mono fun n hn => h.close k k n le_rfl hn hs)
  have e := ((h.uniform.tendsto_at ht).comp (tendsto_add_atTop_nat 1)).sub_const
    (prim (pull a (correction a)) t)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using le_of_tendsto_of_tendsto e.norm ((decay R).div_const 2)
    (Eventually.of_forall fun k => h.contract (h.fits k) h.valid (by positivity) (d k) ht)

end Corridor
end ThreeBody.Spatial.Flyby
