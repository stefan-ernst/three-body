module

public import ThreeBody.CouplingLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Uniform complex limits for velocity and the renormalized position. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Set Filter Topology Metric MeasureTheory

variable {z : ℂ} {t : ℝ}

private theorem tail {w g : ℂ → ℝ → V} {e b : ℝ → ℝ}
    (hc : ∀ z ∈ D, ContinuousOn (g z) ray)
    (hi : ∀ z ∈ D, ∀ t ≥ 0, w z t = w z 0 + prim (g z) t)
    (hb : ContinuousOn b ray) (de : ∀ t ≥ 0, HasDerivAt e (-b t) t)
    (hp : ∀ t ≥ 0, 0 ≤ e t) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ z ∈ D, ∀ t ≥ 0, ‖g z t‖ ≤ b t) :
    TendstoUniformlyOn (fun t z => w z t) (fun z => limUnder atTop (w z)) atTop D ∧
      ∀ z ∈ D, ∀ t ≥ 0, ‖w z t-limUnder atTop (w z)‖ ≤ e t := by
  have inc (z : ℂ) (hz : z ∈ D) (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
      dist (w z t) (w z s) ≤ e s := by
    have pt := hs.trans ht
    have gi := onArc (hc z hz) hs pt
    have bi := onArc hb hs pt
    have d : ∫ r in s..t, -b r = e t-e s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => de r (by rw [uIcc_of_le ht] at hr; exact hs.trans hr.1)) bi.neg
    rw [intervalIntegral.integral_neg] at d
    rw [dist_eq_norm,hi z hz t pt,hi z hz s hs,add_sub_add_left_eq_sub,prim,prim,
      ← intervalIntegral.integral_add_adjacent_intervals (onArc (hc z hz) le_rfl hs) gi,
      add_sub_cancel_left]
    exact (intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun r hr => h z hz r (hs.trans hr.1.le)) bi).trans (by linarith [hp t pt])
  have un : TendstoUniformlyOn (fun t z => w z t) (fun z => limUnder atTop (w z)) atTop D := by
    apply uniform_limit
    rw [uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (0:ℝ)).and (he.eventually (gt_mem_nhds hε)))
    refine ⟨N,fun s hs t ht z hz => ?_⟩
    rcases le_total t s with l|l
    · exact (inc z hz t s (hN t ht).1 l).trans_lt (hN t ht).2
    · rw [dist_comm]
      exact (inc z hz s t (hN s hs).1 l).trans_lt (hN s hs).2
  refine ⟨un,fun z hz t ht => ?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact le_of_tendsto ((un.tendsto_at hz).dist tendsto_const_nhds)
    ((eventually_ge_atTop t).mono fun s hs => inc z hz t s ht hs)

def speed (z : ℂ) := limUnder atTop (velocity z)
def pull (z : ℂ) := z • F (speed z)
def bias (z : ℂ) (t : ℝ) :=
  start + prim (velocity z) t - t • speed z + Real.log (1+t) • pull z
def offset (z : ℂ) := limUnder atTop (bias z)

private theorem top : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id

theorem speed_limit :
    TendstoUniformlyOn (fun t z => velocity z t) speed atTop D ∧
    ∀ z ∈ D, ∀ t ≥ 0, ‖velocity z t-speed z‖ ≤ 8/(1+t) := by
  apply tail (g:=fun z => acc z (velocity z)) (b:=fun t => 8/(1+t)^2)
    (fun z hz => (valid hz).reg.cont_acc z)
  · intro z hz t ht
    rw [fixed hz ht,fixed hz (le_refl 0)]
    simp [step, prim]
  · fun_prop (disch := intro t ht; have : 0 ≤ t := ht; positivity)
  · intro t ht
    apply ((hasDerivAt_const t (8:ℝ)).fun_div ((hasDerivAt_id' t).const_add 1)
      (by positivity)).congr_deriv
    ring
  · exact fun t ht => by positivity
  · exact (tendsto_const_nhds (x:=(8:ℝ))).div_atTop top
  · exact fun _ hz _ ht => (valid hz).bound hz ht

theorem speed_tube (hz : z ∈ D) : Tube (speed z) :=
  tube_limit (speed_limit.1.tendsto_at hz)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (valid hz).tube t ht)

theorem speed_holo : DifferentiableOn ℂ speed D :=
  speed_limit.1.tendstoLocallyUniformlyOn.differentiableOn
    ((eventually_ge_atTop (0:ℝ)).mono analytic_velocity) isOpen_ball

theorem pull_holo : DifferentiableOn ℂ pull D :=
  differentiableOn_id.smul (show DifferentiableOn ℂ (fun z => F (speed z)) D from
    fun z hz => DifferentiableAt.comp_differentiableWithinAt (g:=F) z
      (speed_tube hz).safe.diff (speed_holo z hz))

theorem pull_bound (hz : z ∈ D) : ‖pull z‖ ≤ 1 := by
  have s := speed_tube hz
  have b := near_bounds (p:=speed z) (r:=1) ⟨zero_le_one,le_rfl⟩
    (by norm_num [Near]; exact s)
  rw [pull,norm_smul,Prod.norm_def]
  apply (mul_le_mul_of_nonneg_right (normD hz) (by positivity)).trans
  have a : max ‖(F (speed z)).1‖ ‖(F (speed z)).2‖ ≤ 1/2 :=
    max_le (by linarith [b.2.1]) (by linarith [b.2.2])
  linarith

private theorem position_bound (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖pos (velocity z) t-speed z‖ ≤ 12*(1+Real.log (1+t))/(1+t) := by
  have i : IntervalIntegrable (fun s => 8/(1+s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    fun_prop (disch := intro s hs; have := hs.1; positivity)
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun s => 8*Real.log (1+s)) (8/(1+s)) s := by
    rw [uIcc_of_le ht] at hs
    have := hs.1
    apply ((((hasDerivAt_id' s).const_add 1).log (by positivity)).const_mul 8).congr_deriv
    ring
  have a := intervalIntegral.norm_integral_le_of_norm_le ht
    (f:=fun s => velocity z s-speed z)
    (Eventually.of_forall fun s hs => speed_limit.2 z hz s hs.1.le) i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i, intervalIntegral.integral_sub
    (onArc (valid hz).cont le_rfl ht) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,add_zero,Real.log_one,mul_zero,sub_zero] at a
  have eq : pos (velocity z) t-speed z =
      (1+t)⁻¹ • ((start-speed z)+(prim (velocity z) t-t • speed z)) := by
    rw [pos]
    apply (smul_right_injective V (by positivity : (1:ℝ)+t ≠ 0))
    dsimp only
    rw [smul_sub,smul_inv_smul₀ (by positivity),smul_inv_smul₀ (by positivity)]
    module
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div,
    div_le_div_iff_of_pos_right (by positivity)]
  apply (norm_add_le _ _).trans
  have s : ‖start‖ ≤ 1 := by simp [start,Prod.norm_def]
  unfold prim
  linarith [norm_sub_le start (speed z), (speed_tube hz).safe.size,
    Real.log_nonneg (show 1 ≤ 1+t by linarith)]

private def adjusted (z : ℂ) (t : ℝ) := velocity z t + (1+t)⁻¹ • pull z
private def change (z : ℂ) (t : ℝ) := acc z (velocity z) t - ((1+t)^2)⁻¹ • pull z
private def rate (t : ℝ) := 48000*((1+Real.log (1+t))/(1+t)^2)
def allowance (t : ℝ) := 48000*((2+Real.log (1+t))/(1+t))

private theorem decay (a : ℝ) :
    Tendsto (fun t : ℝ => (a+Real.log (1+t))/(1+t)) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x:=a)).div_atTop top).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top)
  simpa [add_div,Function.comp_def] using h

private theorem adjusted_bound (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖adjusted z t-speed z‖ ≤ rate t := by
  have a := tail (w:=adjusted) (g:=change) (e:=rate)
    (b:=fun t => 48000*((1+2*Real.log (1+t))/(1+t)^3))
  have h (w : ℂ) (hw : w ∈ D) : ContinuousOn (change w) ray := by
    have c := (valid hw).reg.cont_acc w
    unfold change
    fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity)
  have eq (w : ℂ) (hw : w ∈ D) (s : ℝ) (hs : 0 ≤ s) :
      adjusted w s = adjusted w 0 + prim (change w) s := by
    have i : IntervalIntegrable (fun r : ℝ => ((1+r)^2)⁻¹ • pull w) volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs]
      fun_prop (disch := intro r hr; have := hr.1; positivity)
    have d (r : ℝ) (hr : r ∈ uIcc 0 s) :
        HasDerivAt (fun r : ℝ => -(1+r)⁻¹ • pull w) (((1+r)^2)⁻¹ • pull w) r := by
      rw [uIcc_of_le hs] at hr
      have := hr.1
      apply HasDerivAt.smul_const
      apply (((hasDerivAt_id' r).const_add 1).inv (by positivity)).neg.congr_deriv
      ring
    unfold change prim
    rw [adjusted,adjusted,fixed hw hs,fixed hw (le_refl 0),
      intervalIntegral.integral_sub (onArc ((valid hw).reg.cont_acc w) le_rfl hs) i,
      intervalIntegral.integral_eq_sub_of_hasDerivAt d i]
    simp only [step,prim,intervalIntegral.integral_same,neg_smul]
    abel
  have lim : Tendsto (adjusted z) atTop (𝓝 (speed z)) := by
    unfold adjusted
    simpa using (speed_limit.1.tendsto_at hz).add
      (top.inv_tendsto_atTop.smul_const (pull z))
  have r := a h eq (by fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity))
    (fun s hs => by
      have d := (hasDerivAt_id' s).const_add 1
      apply ((((d.log (by positivity)).const_add 1).fun_div (d.fun_pow 2)
        (by positivity)).const_mul 48000).congr_deriv
      push_cast
      field_simp
      ring)
    (fun s hs => by
      have := Real.log_nonneg (show 1 ≤ 1+s by linarith)
      unfold rate
      positivity)
    (by unfold rate; simpa [div_div,pow_two] using ((decay 1).div_atTop top).const_mul 48000)
    (fun w hw s hs => by
      rw [change,acc,pull,← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have l := (forceLip ((valid hw).safe hs) (speed_tube hw).safe).trans
        (mul_le_mul_of_nonneg_left (position_bound hw hs) (by norm_num))
      apply (mul_le_mul_of_nonneg_left (mul_le_mul (normD hw) l (norm_nonneg _) (by norm_num))
        (by positivity : 0 ≤ ((1+s)^2)⁻¹)).trans
      field_simp
      linarith [Real.log_nonneg (show 1 ≤ 1+s by linarith)])
  rw [← tendsto_nhds_unique (r.1.tendsto_at hz) lim]
  exact r.2 z hz t ht

theorem offset_limit :
    TendstoUniformlyOn (fun t z => bias z t) offset atTop D ∧
    ∀ z ∈ D, ∀ t ≥ 0, ‖bias z t-offset z‖ ≤ allowance t := by
  apply tail (g:=fun z s => adjusted z s-speed z) (b:=rate)
  · intro z hz
    have c := (valid hz).cont
    unfold adjusted
    fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity)
  · intro z hz t ht
    have i : IntervalIntegrable (fun s : ℝ => (1+s)⁻¹ • pull z) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      fun_prop (disch := intro s hs; have := hs.1; positivity)
    have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
        HasDerivAt (fun s => Real.log (1+s) • pull z) ((1+s)⁻¹ • pull z) s := by
      rw [uIcc_of_le ht] at hs
      have := hs.1
      simpa only [one_div] using (((hasDerivAt_id' s).const_add 1).log (by positivity)).smul_const (pull z)
    have v := onArc (valid hz).cont le_rfl ht
    simp only [bias,adjusted,prim,intervalIntegral.integral_same,add_zero,Real.log_one,zero_smul,
      intervalIntegral.integral_sub (v.add i) intervalIntegrable_const,
      intervalIntegral.integral_add v i,intervalIntegral.integral_eq_sub_of_hasDerivAt d i,
      intervalIntegral.integral_const,sub_zero]
    abel
  · unfold rate
    fun_prop (disch := intro s hs; have : 0 ≤ s := hs; positivity)
  · intro s hs
    have d := (hasDerivAt_id' s).const_add 1
    apply ((((d.log (by positivity)).const_add 2).fun_div d (by positivity)).const_mul 48000).congr_deriv
    unfold rate
    field_simp
    ring
  · intro s hs
    have := Real.log_nonneg (show 1 ≤ 1+s by linarith)
    unfold allowance
    positivity
  · unfold allowance; simpa using (decay 2).const_mul 48000
  · exact fun _ hz _ ht => adjusted_bound hz ht

theorem offset_holo : DifferentiableOn ℂ offset D := by
  apply offset_limit.1.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have v := prim_holo (fun z hz => (valid hz).cont) analytic_velocity
    (fun z hz => (valid hz).reg.bound) ht
  exact (((differentiableOn_const start).add v).sub (speed_holo.const_smul t)).add
    (pull_holo.const_smul (Real.log (1+t)))

theorem offset_bound (hz : z ∈ D) : ‖offset z‖ ≤ 96001 := by
  have a := offset_limit.2 z hz 0 le_rfl
  simp [bias,prim,allowance] at a
  have s : ‖start‖ ≤ 1 := by simp [start,Prod.norm_def]
  have h := norm_sub_le start (start-offset z)
  rw [sub_sub_cancel] at h
  linarith

end ThreeBody.Escape.Coupling
