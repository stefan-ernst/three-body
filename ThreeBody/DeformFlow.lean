module

public import ThreeBody.DeformDisk
public import ThreeBody.CouplingSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A holomorphic family with common free speed and the same endpoint
as the unit launch. Both disks use the same convergence and tail lemmas. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Filter Topology Metric Set

def iter : ℕ → ℂ → ℝ → V
  | 0, z => fun _ => launch z
  | n+1, z => fun t => launch z + prim (acc (w z) (iter n z)) t

variable {z : ℂ} {t : ℝ}

theorem fit (n : ℕ) (hz : z ∈ D) : Fits z (iter n z) := by
  induction n with
  | zero => exact ⟨continuousOn_const,fun _ _ => by norm_num [iter,launch,Close]⟩
  | succ n ih => exact ih.next hz

theorem dw : DifferentiableOn ℂ w D := by unfold w; fun_prop
theorem dl : DifferentiableOn ℂ launch D := by unfold launch w; fun_prop

theorem accel_holo {v : ℂ → ℝ → V} (h : ∀ z ∈ D, Regular (v z))
    (d : ∀ t ≥ 0, DifferentiableOn ℂ (fun z => v z t) D) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => acc (w z) (v z) t) D := by
  have p : DifferentiableOn ℂ (fun z => pos (v z) t) D :=
    ((differentiableOn_const start).add (prim_holo (fun z hz => (h z hz).cont)
      d (fun z hz => (h z hz).bound) ht)).const_smul (1+t)⁻¹
  have f : DifferentiableOn ℂ (fun z => F (pos (v z) t)) D :=
    fun z hz => DifferentiableAt.comp_differentiableWithinAt (g:=F) z
      ((h z hz).safe _ ht).diff (p z hz)
  exact (dw.smul f).const_smul ((1+t)^2)⁻¹

theorem hol (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => iter n z t) D := by
  induction n generalizing t with
  | zero => exact dl
  | succ n ih =>
    have r (z : ℂ) (hz : z ∈ D) := (fit n hz).reg hz
    exact dl.add (prim_holo (f:=fun z => acc (w z) (iter n z))
      (fun z hz => (r z hz).cont_acc _) (fun _ hs => accel_holo r ih hs)
      (fun _ hz s hs => ((fit n hz).bound hz hs).trans
        (div_le_self (by norm_num) (one_le_pow₀ (by linarith)))) ht)

def lim (z : ℂ) (t : ℝ) := limUnder atTop fun n => iter n z t

theorem uni : TendstoUniformlyOn (fun n (x : ℂ × ℝ) => iter n x.1 x.2)
    (fun x => lim x.1 x.2) atTop (D ×ˢ ray) :=
  picard_uniform (I:=iter) (a:=launch) (g:=w) subdisk
    (fun n _ h => (fit n h).reg h) (fun _ _ _ => rfl)

theorem validLim (hz : z ∈ D) : Fits z (lim z) := by
  have h : TendstoUniformlyOn (fun n => iter n z) (lim z) atTop ray :=
    (uni.comp (fun t => (z,t))).mono (fun _ ht => ⟨hz,ht⟩)
  refine ⟨h.continuousOn (Eventually.of_forall fun n => (fit n hz).cont).frequently,
    fun t ht => ?_⟩
  have l := h.tendsto_at ht
  exact ⟨le_of_tendsto (l.fst_nhds.sub_const _).norm
    (Eventually.of_forall fun n => ((fit n hz).near t ht).1),
    le_of_tendsto (l.snd_nhds.sub_const _).norm
    (Eventually.of_forall fun n => ((fit n hz).near t ht).2)⟩

def flow : Flow where
  v := lim
  init := launch
  g := w
  small := subdisk
  analytic := dw
  reg h := (validLim h).reg h
  safe h t ht := (bounds h ⟨zero_le_one,le_rfl⟩ ((validLim h).near t ht)).1
  holo t ht := by
    have h : TendstoUniformlyOn (fun n z => iter n z t) (fun z => lim z t) atTop D :=
      (uni.comp (fun z => (z,t))).mono (fun _ hz => ⟨hz,ht⟩)
    exact h.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => hol n t ht) isOpen_ball
  eqn hz _ ht := picard_fixed (I:=iter) (a:=launch) (g:=w) subdisk
    (fun n _ h => (fit n h).reg h) (fun _ _ _ => rfl) hz ((validLim hz).reg hz)
    (fun s hs => uni.tendsto_at (x:=(_,s)) ⟨hz,hs⟩) ht
  bound h _ ht := (validLim h).bound h ht

def path (t : ℝ) (z : ℂ) := start + prim (flow.v z) t
theorem path_holo (ht : 0 ≤ t) : DifferentiableOn ℂ (path t) D :=
  (differentiableOn_const start).add (prim_holo (fun _ h => (flow.reg h).cont)
    flow.holo (fun _ h => (flow.reg h).bound) ht)

theorem at_unit (ht : 0 ≤ t) : flow.v target t = velocity 1 t := by
  symm
  apply identify (by norm_num [D,mem_ball]) (flow.reg inside) _ ht
  intro s hs
  have e := flow.eqn inside hs
  change flow.v target s = launch target + prim (acc (w target) (flow.v target)) s at e
  rw [full,show launch target = free by norm_num [launch,full,free]] at e
  exact e

theorem at_path (ht : 0 ≤ t) : path t target = arc t 1 := by
  apply congrArg (start + ·)
  exact intervalIntegral.integral_congr fun s hs => at_unit (by
    rw [uIcc_of_le ht] at hs; exact hs.1)

theorem at_infinity : flow.speed target = speed 1 ∧ flow.pull target = pull 1 ∧
    flow.offset target = offset 1 := by
  have h : (1:ℂ) ∈ D := by norm_num [D,mem_ball]
  have e := tendsto_nhds_unique (flow.speed_limit.1.tendsto_at inside)
    ((speed_limit.1.tendsto_at h).congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht =>
      (at_unit ht).symm))
  have p : flow.pull target = pull 1 := by
    change w target • F (flow.speed target) = _
    rw [full,e,pull]
  refine ⟨e,p,tendsto_nhds_unique (flow.offset_limit.1.tendsto_at inside)
    ((offset_limit.1.tendsto_at h).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  change arc s 1 - s • speed 1 + _ = path s target - s • flow.speed target + _
  rw [e,at_path hs]
  exact congrArg (_ + Real.log (1+s) • ·) p.symm

theorem tail_at_target {f : ℂ → V} {M : ℝ} (h : DifferentiableOn ℂ f D)
    (b : ∀ z ∈ D, ‖f z‖ ≤ M) (N : ℕ) :
    ‖f target-trunc f target N‖ ≤ 21*M*(20/21)^N := by
  have a := series h inside
  have e := a.summable.sum_add_tsum_nat_add N
  rw [a.tsum_eq] at e
  rw [trunc,sub_eq_iff_eq_add'.mpr e.symm]
  have s := (summable_nat_add_iff N).mpr a.summable
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 20/21)
    (by norm_num)).mul_left (M*(20/21)^N)
  refine (s.hasSum.norm_le_of_bounded geo (fun i => ?_)).trans_eq (by ring)
  rw [norm_smul,norm_pow,target,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (coeff_bound h b _) (by positivity)).trans_eq
  rw [← mul_div_assoc, mul_comm _ M, mul_div_assoc, ← div_pow]
  norm_num
  rw [pow_add]
  ring

theorem predict (f : Flight 1) (ht : 0 ≤ t) (N : ℕ) :
    HasSum (fun n => target^n • coeff (path t) n) ((f.x t:ℂ),(f.y t:ℂ)) ∧
    ‖((f.x t:ℂ),(f.y t:ℂ))-trunc (path t) target N‖ ≤
      21*(1+10*t)*(20/21)^N := by
  have e : path t target = ((f.x t:ℂ),(f.y t:ℂ)) := by
    rw [at_path ht]
    simpa [arc] using real_position f one_pos le_rfl ht
  rw [← e]
  refine ⟨series (path_holo ht) inside,tail_at_target (path_holo ht) (fun z hz => ?_) N⟩
  have a := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=10) (f:=flow.v z) (fun s hs => by
      rw [uIoc_of_le ht] at hs; exact (flow.reg hz).bound s hs.1.le)
  rw [sub_zero,abs_of_nonneg ht] at a
  exact (norm_add_le _ _).trans (add_le_add (by simp [start,Prod.norm_def]) a)

theorem scattering_sums :
    HasSum (fun n => target^n • coeff flow.speed n) (speed 1) ∧
    HasSum (fun n => target^n • coeff flow.pull n) (pull 1) ∧
    HasSum (fun n => target^n • coeff flow.offset n) (offset 1) := by
  rw [← at_infinity.1,← at_infinity.2.1,← at_infinity.2.2]
  exact ⟨series flow.speed_holo inside,series flow.pull_holo inside,series flow.offset_holo inside⟩

end ThreeBody.Escape.Coupling.Deform
