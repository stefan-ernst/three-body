module

public import ThreeBody.SpatialForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unknown is the velocity minus the free dilation speed 5P.
This keeps the bound on the Taylor remainder independent of the
diameter of the configuration and of its distance from the origin. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Filter Topology Set Metric

namespace Input
variable (a : Input)

def pos (u : ℝ → State) (t : ℝ) := lift a.p + (1+5*t)⁻¹ • prim u t
def pull (z : ℂ) (u : ℝ → State) (t : ℝ) :=
  ((1+5*t)^2)⁻¹ • z • a.force (a.pos u t)
def step (z : ℂ) (u : ℝ → State) (t : ℝ) := z • a.delta + prim (a.pull z u) t
def iter : ℕ → ℂ → ℝ → State
  | 0, _ => fun _ => 0
  | n+1, z => a.step z (iter n z)
def correction (z : ℂ) (t : ℝ) := limUnder atTop fun n => a.iter n z t
def displacement (t : ℝ) (z : ℂ) := prim (a.correction z) t

end Input

structure Fits (R : ℝ) (u : ℝ → State) : Prop where
  cont : ContinuousOn u ray
  bound : ∀ t ≥ 0, ‖u t‖ ≤ R/16

variable {a : Input} {R t : ℝ} {z : ℂ} {u v : ℝ → State}

theorem primitive_bound {b : ℝ} (h : ∀ s ≥ 0, ‖u s‖ ≤ b) (ht : 0 ≤ t) :
    ‖prim u t‖ ≤ b*t := by
  have i := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=u) (C:=b) (fun s hs => h s (by rw [uIoc_of_le ht] at hs; exact hs.1.le))
  rwa [sub_zero,abs_of_nonneg ht] at i

private theorem normalized {b : ℝ} (hb : 0 ≤ b) (h : ∀ s ≥ 0, ‖u s‖ ≤ b) (ht : 0 ≤ t) :
    ‖(1+5*t)⁻¹ • prim u t‖ ≤ b/5 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith [primitive_bound h ht]

theorem Fits.near (hu : Fits R u) (a : Input) (ht : 0 ≤ t) :
    ‖a.pos u t-lift a.p‖ ≤ R/80 := by
  rw [Input.pos,add_sub_cancel_left]
  exact (normalized ((norm_nonneg _).trans (hu.bound t ht)) hu.bound ht).trans_eq (by ring)

namespace Admits
variable (h : Admits a R)
include h

theorem continuous (hu : Fits R u) (z : ℂ) : ContinuousOn (a.pull z u) ray := by
  have hr := h.radius
  have cp : ContinuousOn (a.pos u) ray := by
    have := prim_cont hu.cont
    unfold Input.pos
    fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity)
  have cf : ContinuousOn (fun s => a.force (a.pos u s)) ray := fun s hs =>
    (h.diff ((hu.near a hs).trans (by linarith))).continuousAt.comp_continuousWithinAt (cp s hs)
  unfold Input.pull
  fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity)

theorem size_pull (hu : Fits R u) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖a.pull z u t‖ ≤ 5*(R/40)/(1+5*t)^2 := by
  have hr := h.radius
  rw [Input.pull,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul (normD hz) (h.bound ((hu.near a ht).trans (by linarith)))
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem fits (n : ℕ) (hz : z ∈ D) : Fits R (a.iter n z) := by
  have hr := h.radius
  induction n with
  | zero => exact ⟨continuousOn_const,fun _ _ => by rw [Input.iter,norm_zero]; positivity⟩
  | succ n ih =>
    refine ⟨continuousOn_const.add (prim_cont (h.continuous ih z)),fun t ht => ?_⟩
    rw [Input.iter,Input.step]
    apply (norm_add_le _ _).trans
    have m := impulse_le (k:=5) (b:=R/40) (by norm_num) (by positivity)
      (fun s hs => h.size_pull ih hz hs) ht
    rw [norm_smul]
    linarith [mul_le_mul (normD hz) h.drift (norm_nonneg _) (by norm_num)]

theorem hol (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => a.iter n z t) D := by
  have hr := h.radius
  induction n generalizing t with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have d (s : ℝ) (hs : 0 ≤ s) : DifferentiableOn ℂ (fun z => a.pull z (a.iter n z) s) D := by
      have p : DifferentiableOn ℂ (fun z => a.pos (a.iter n z) s) D :=
        (differentiableOn_const _).add ((prim_holo (fun z hz => (h.fits n hz).cont) ih
          (fun z hz => (h.fits n hz).bound) hs).const_smul (1+5*s)⁻¹)
      have f : DifferentiableOn ℂ (fun z => a.force (a.pos (a.iter n z) s)) D :=
        fun z hz => DifferentiableAt.comp_differentiableWithinAt (g:=a.force) z
          (h.diff (((h.fits n hz).near a hs).trans (by linarith))) (p z hz)
      exact (differentiableOn_id.smul f).const_smul ((1+5*s)^2)⁻¹
    exact (differentiableOn_id.smul (differentiableOn_const a.delta)).add
      (prim_holo (fun z hz => h.continuous (h.fits n hz) z) d (fun _ hz s hs =>
        (h.size_pull (h.fits n hz) hz hs).trans (div_le_self (by positivity)
          (one_le_pow₀ (by linarith)))) ht)

theorem contract (hu : Fits R u) (hv : Fits R v) (hz : z ∈ D)
    {b : ℝ} (hb : 0 ≤ b) (d : ∀ s ≥ 0, ‖u s-v s‖ ≤ b) (ht : 0 ≤ t) :
    ‖a.step z u t-a.step z v t‖ ≤ b/2 := by
  rw [Input.step,Input.step,add_sub_add_left_eq_sub,prim,prim,← intervalIntegral.integral_sub
    (onArc (h.continuous hu z) le_rfl ht) (onArc (h.continuous hv z) le_rfl ht)]
  apply impulse_le (k:=5) (by norm_num) (by positivity) _ ht
  intro s hs
  have p : ‖a.pos u s-a.pos v s‖ ≤ b/5 := by
    rw [Input.pos,Input.pos,add_sub_add_left_eq_sub,← smul_sub,prim,prim,
      ← intervalIntegral.integral_sub (onArc hu.cont le_rfl hs) (onArc hv.cont le_rfl hs)]
    exact normalized hb (u:=fun r => u r-v r) d hs
  rw [Input.pull,Input.pull,← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have l := h.lip (hu.near a hs) (hv.near a hs)
  linarith [mul_le_mul (normD hz) l (norm_nonneg _) (by norm_num)]

private theorem close (hz : z ∈ D) (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) (ht : 0 ≤ t) :
    ‖a.iter m z t-a.iter n z t‖ ≤ R*(1/2)^k := by
  have hr := h.radius
  induction k generalizing m n t with
  | zero =>
    apply (norm_sub_le _ _).trans
    rw [pow_zero,mul_one]
    linarith [(h.fits m hz).bound t ht,(h.fits n hz).bound t ht]
  | succ k ih =>
    cases m <;> cases n <;> try omega
    rename_i m n
    exact (h.contract (h.fits m hz) (h.fits n hz) hz (b:=R*(1/2)^k) (by positivity)
      (fun _ hs => ih m n (by omega) (by omega) hs) ht).trans_eq (by rw [pow_succ]; ring)

omit h in
private theorem decay (R : ℝ) : Tendsto (fun k : ℕ => R*(1/2)^k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R

theorem uniform : TendstoUniformlyOn (fun n (x : ℂ × ℝ) => a.iter n x.1 x.2)
    (fun x => a.correction x.1 x.2) atTop (D ×ˢ ray) := by
  apply uniform_limit
  rw [uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := ((decay R).eventually (gt_mem_nhds hε)).exists
  exact ⟨k,fun m hm n hn _ hx => by
    rw [dist_eq_norm]; exact (h.close hx.1 k m n hm hn hx.2).trans_lt hk⟩

theorem valid (hz : z ∈ D) : Fits R (a.correction z) := by
  have l : TendstoUniformlyOn (fun n => a.iter n z) (a.correction z) atTop ray :=
    (h.uniform.comp (fun t => (z,t))).mono (fun _ ht => ⟨hz,ht⟩)
  exact ⟨l.continuousOn (Eventually.of_forall fun n => (h.fits n hz).cont).frequently,
    fun _ ht => le_of_tendsto (l.tendsto_at ht).norm
      (Eventually.of_forall fun n => (h.fits n hz).bound _ ht)⟩

theorem fixed (hz : z ∈ D) (ht : 0 ≤ t) :
    a.correction z t = a.step z (a.correction z) t := by
  have hr := h.radius
  have l (s : ℝ) (hs : 0 ≤ s) := h.uniform.tendsto_at (x:=(z,s)) ⟨hz,hs⟩
  have d (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : ‖a.iter k z s-a.correction z s‖ ≤ R*(1/2)^k :=
    le_of_tendsto ((tendsto_const_nhds (x:=a.iter k z s)).sub (l s hs)).norm
      ((eventually_ge_atTop k).mono fun n hn => h.close hz k k n le_rfl hn hs)
  have e := ((l t ht).comp (tendsto_add_atTop_nat 1)).sub_const (a.step z (a.correction z) t)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using le_of_tendsto_of_tendsto e.norm ((decay R).div_const 2)
    (Eventually.of_forall fun k =>
      h.contract (h.fits k hz) (h.valid hz) hz (by positivity) (d k) ht)

theorem correction_holo (s : ℝ) (hs : 0 ≤ s) :
    DifferentiableOn ℂ (fun z => a.correction z s) D := by
  have l : TendstoUniformlyOn (fun n z => a.iter n z s) (fun z => a.correction z s) atTop D :=
    (h.uniform.comp (fun z => (z,s))).mono (fun _ hz => ⟨hz,hs⟩)
  exact l.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => h.hol n s hs) isOpen_ball

theorem analytic (ht : 0 ≤ t) : DifferentiableOn ℂ (a.displacement t) D :=
  prim_holo (fun _ hz => (h.valid hz).cont) h.correction_holo (fun _ hz => (h.valid hz).bound) ht

theorem tail (ht : 0 ≤ t) (n : ℕ) :
    ‖a.displacement t 1-trunc (a.displacement t) 1 n‖ ≤ R*t/8/2^n :=
  (remainder (h.analytic ht) (fun _ hz => primitive_bound (h.valid hz).bound ht)
    (by simp) n).trans_eq (by ring)

end Admits
end ThreeBody.Spatial
