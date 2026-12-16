module

public import ThreeBody.CouplingReal
public import ThreeBody.EscapeCertificate
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power series at zero gravity. A term of index k uses at most k
Picard substitutions, even though we solve on the full coupling disk. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Filter Topology Set Metric

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def coeff (f : ℂ → E) (n : ℕ) : E :=
  (n.factorial:ℂ)⁻¹ • iteratedDeriv n f 0
def trunc (f : ℂ → E) (z : ℂ) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N, z^n • coeff f n

variable {f : ℂ → E} {z : ℂ} {M : ℝ}

theorem series (h : DifferentiableOn ℂ f D) (hz : z ∈ D) :
    HasSum (fun n => z^n • coeff f n) (f z) := by
  apply (Complex.hasSum_taylorSeries_on_ball h hz).congr_fun
  intro n
  rw [coeff,sub_zero,smul_comm]

private theorem cauchy (h : DifferentiableOn ℂ f D) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 2)
    (b : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coeff f n‖ ≤ M/r^n := by
  have d := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1
    (h.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hr.2))).diffContOnCl b
  rw [coeff,norm_smul,norm_inv,Complex.norm_natCast]
  have hp : (0:ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [inv_mul_le_iff₀ hp,← mul_div_assoc]
  exact d

theorem coeff_bound (h : DifferentiableOn ℂ f D) (b : ∀ z ∈ D, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coeff f n‖ ≤ M/2^n := by
  have c : ContinuousAt (fun r : ℝ => M/r^n) 2 := by fun_prop (disch := positivity)
  apply ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 2)))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<2)] with r hr
  exact cauchy h hr (fun z hz => b z (closedBall_subset_ball hr.2 (sphere_subset_closedBall hz))) n

theorem remainder (h : DifferentiableOn ℂ f D) (b : ∀ z ∈ D, ‖f z‖ ≤ M)
    (hz : ‖z‖ ≤ 1) (N : ℕ) :
    ‖f z-trunc f z N‖ ≤ 2*M/2^N := by
  have a := series h (z:=z) (by rw [mem_ball,dist_zero_right]; linarith)
  have e := a.summable.sum_add_tsum_nat_add N
  rw [a.tsum_eq] at e
  rw [trunc,sub_eq_iff_eq_add'.mpr e.symm]
  have s := (summable_nat_add_iff N).mpr a.summable
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (M/2^N)
  refine (s.hasSum.norm_le_of_bounded geo (fun i => ?_)).trans_eq (by ring)
  rw [norm_smul,norm_pow]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
  exact (coeff_bound h b _).trans_eq (by rw [pow_add,div_pow]; ring)

end

variable {f g : ℂ → V} {z : ℂ} {t M : ℝ}

theorem scattering_series (hz : z ∈ D) :
    HasSum (fun n => z^n • coeff speed n) (speed z) ∧
    HasSum (fun n => z^n • coeff pull n) (pull z) ∧
    HasSum (fun n => z^n • coeff offset n) (offset z) :=
  ⟨series speed_holo hz,series pull_holo hz,series offset_holo hz⟩

theorem scattering_error (hz : ‖z‖ ≤ 1) (N : ℕ) :
    ‖speed z-trunc speed z N‖ ≤ 20/2^N ∧
    ‖pull z-trunc pull z N‖ ≤ 2/2^N ∧
    ‖offset z-trunc offset z N‖ ≤ 192002/2^N := by
  refine ⟨?_,?_,?_⟩
  · exact (remainder speed_holo (fun _ h => (speed_tube h).safe.size) hz N).trans_eq (by norm_num)
  · exact (remainder pull_holo (fun _ h => pull_bound h) hz N).trans_eq (by norm_num)
  · exact (remainder offset_holo (fun _ h => offset_bound h) hz N).trans_eq (by norm_num)

-- Cauchy's estimate on shrinking circles turns O(z^(n+1)) into
-- exact equality of the nth coefficients.
private theorem agree (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    (n : ℕ) (b : ∀ z ∈ D, ‖f z-g z‖ ≤ M*‖z‖^(n+1)) : coeff f n = coeff g n := by
  have a : ‖coeff (f-g) n‖ ≤ 0 := by
    have l : Tendsto (fun r : ℝ => M*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul M
    apply ge_of_tendsto l
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<2)] with r hr
    have p := hr.1
    apply (cauchy (hf.sub hg) hr (M:=M*r^(n+1)) (fun z hz => by
      have u := b z (closedBall_subset_ball hr.2 (sphere_subset_closedBall hz))
      rw [mem_sphere,dist_zero_right] at hz
      rw [hz] at u
      exact u) n).trans_eq
    rw [pow_succ]
    field_simp
  have e := norm_eq_zero.mp (le_antisymm a (norm_nonneg _))
  have d : D ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num)
  rw [coeff,iteratedDeriv_sub (hf.analyticAt d).contDiffAt (hg.analyticAt d).contDiffAt,
    smul_sub,sub_eq_zero] at e
  exact e

private theorem pos_error {u v : ℝ → V} (a : Good u) (b : Good v)
    (h : ∀ t ≥ 0, ‖u t-v t‖ ≤ M) (ht : 0 ≤ t) :
    ‖prim u t-prim v t‖ ≤ M*t ∧ ‖pos u t-pos v t‖ ≤ M := by
  have i := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=M) (f:=fun s => u s-v s) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      exact h s hs.1.le)
  rw [intervalIntegral.integral_sub (onArc a.cont le_rfl ht) (onArc b.cont le_rfl ht),
    sub_zero,abs_of_nonneg ht] at i
  refine ⟨i,?_⟩
  rw [pos,pos,← smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  unfold prim
  linarith [(norm_nonneg _).trans (h t ht)]

private theorem impulse_bound (w : ℝ → V) (k : ℝ) (hk : 0 ≤ k)
    (hw : ∀ s ≥ 0, ‖w s‖ ≤ k/(1+s)^2) (ht : 0 ≤ t) : ‖prim w t‖ ≤ k := by
  have i : IntervalIntegrable (fun s => k/(1+s)^2) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    fun_prop (disch := intro s hs; have := hs.1; positivity)
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun s hs => hw s hs.1.le) i).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => k*s/(1+s))
    (fun s hs => by
      rw [uIcc_of_le ht] at hs
      simpa [neg_div] using impulse_deriv 0 (-k) 1 zero_le_one hs.1) i]
  field_simp
  linarith

private theorem order (n : ℕ) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖velocity z t-iterate n z t‖ ≤ (8*2000^n)*‖z‖^(n+1) := by
  induction n generalizing t with
  | zero =>
    rw [fixed hz ht,step,iterate,add_sub_cancel_left,pow_zero,mul_one,pow_one]
    have d (s : ℝ) (hs : 0 ≤ s) : ‖acc z (velocity z) s‖ ≤ 8*‖z‖/(1+s)^2 := by
      have a := (near_bounds (frac hs) ((valid hz).near hs)).2
      have x : 1 ≤ (1+3*(s/(1+s)))^2 := one_le_pow₀ (by
        linarith [(frac hs).1])
      have b : ‖F (pos (velocity z) s)‖ ≤ 8 := by
        rw [Prod.norm_def]
        exact max_le (a.1.trans ((div_le_self (by norm_num) x).trans (by norm_num)))
          (a.2.trans ((div_le_self (by norm_num) x).trans (by norm_num)))
      rw [acc,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (norm_nonneg _))
        (by positivity : 0 ≤ ((1+s)^2)⁻¹)).trans_eq (by ring)
    exact impulse_bound _ _ (by positivity) d ht
  | succ n ih =>
    rw [fixed hz ht,iterate,step,step,add_sub_add_left_eq_sub]
    have a := valid hz
    have b := good n hz
    rw [prim,prim,← intervalIntegral.integral_sub (onArc (a.reg.cont_acc z) le_rfl ht)
      (onArc (b.reg.cont_acc z) le_rfl ht)]
    let k := 8*2000^(n+1)*‖z‖^(n+1+1)
    have d (s : ℝ) (hs : 0 ≤ s) :
        ‖acc z (velocity z) s-acc z (iterate n z) s‖ ≤ k/(1+s)^2 := by
      rw [acc,acc,← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have l := (forceLip (a.safe hs) (b.safe hs)).trans
        (mul_le_mul_of_nonneg_left (pos_error a b (fun _ h => ih h) hs).2 (by norm_num))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (norm_nonneg _))
        (by positivity : 0 ≤ ((1+s)^2)⁻¹)).trans_eq (by unfold k; ring)
    exact impulse_bound _ k (by unfold k; positivity) d ht

theorem finite_velocity (n : ℕ) (ht : 0 ≤ t) :
    coeff (fun z => velocity z t) n = coeff (fun z => iterate n z t) n :=
  agree (analytic_velocity t ht) (holo n t ht) n (fun _ hz => order n hz ht)

def arc (t : ℝ) (z : ℂ) := start + prim (velocity z) t
def arcTerm (t : ℝ) (n : ℕ) := coeff (fun z => start + prim (iterate n z) t) n

theorem arc_holo (ht : 0 ≤ t) : DifferentiableOn ℂ (arc t) D :=
  (differentiableOn_const start).add (prim_holo (fun _ hz => (valid hz).cont)
    analytic_velocity (fun _ hz => (valid hz).reg.bound) ht)

theorem finite_arc (n : ℕ) (ht : 0 ≤ t) : coeff (arc t) n = arcTerm t n := by
  have h := (differentiableOn_const start).add (prim_holo (fun z hz => (good n hz).cont)
    (holo n) (fun z hz => (good n hz).reg.bound) ht)
  apply agree (arc_holo ht) h n (M:=8*2000^n*t)
  intro z hz
  simp only [arc,Pi.add_apply,add_sub_add_left_eq_sub]
  exact (pos_error (valid hz) (good n hz) (fun _ hs => order n hz hs) ht).1.trans_eq (by ring)

theorem difference (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    (b : ∀ z ∈ D, ‖f z-g z‖ ≤ M) (n : ℕ) :
    ‖coeff f n-coeff g n‖ ≤ M/2^n := by
  have e := coeff_bound (hf.sub hg) b n
  have d : D ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num)
  rw [coeff,iteratedDeriv_sub (hf.analyticAt d).contDiffAt (hg.analyticAt d).contDiffAt,
    smul_sub] at e
  exact e

private theorem force_holo {u : ℂ → V} (hu : DifferentiableOn ℂ u D)
    (h : ∀ z ∈ D, Tube (u z)) : DifferentiableOn ℂ (fun z => z • F (u z)) D :=
  differentiableOn_id.smul (show DifferentiableOn ℂ (fun z => F (u z)) D from
    fun z hz => DifferentiableAt.comp_differentiableWithinAt (g:=F) z
      (h z hz).safe.diff (hu z hz))

private theorem force_error {p q : V} (hz : z ∈ D) (a : Tube p) (b : Tube q) :
    ‖z • F p-z • F q‖ ≤ 4000*‖p-q‖ := by
  rw [← smul_sub,norm_smul]
  exact (mul_le_mul (normD hz) (forceLip a.safe b.safe)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Finite-depth integrals suffice for each outgoing velocity and force coefficient. -/
theorem recover_speed (n : ℕ) (ht : 0 ≤ t) :
    ‖coeff (fun z => iterate n z t) n-coeff speed n‖ ≤ (8/(1+t))/2^n ∧
    ‖coeff (fun z => z • F (iterate n z t)) n-coeff pull n‖ ≤ (32000/(1+t))/2^n := by
  have h := analytic_velocity t ht
  have v := force_holo h (fun _ hz => (valid hz).tube t ht)
  have i := force_holo (holo n t ht) (fun _ hz => (good n hz).tube t ht)
  have eq := agree v i n (M:=4000*(8*2000^n)) (fun z hz =>
    (force_error hz ((valid hz).tube t ht) ((good n hz).tube t ht)).trans
      ((mul_le_mul_of_nonneg_left (order n hz ht) (by norm_num : (0:ℝ) ≤ 4000)).trans_eq
        (by ring)))
  rw [← finite_velocity n ht,← eq]
  refine ⟨difference h speed_holo (fun z hz => speed_limit.2 z hz t ht) n,
    difference v pull_holo (fun z hz => ?_) n⟩
  exact (force_error hz ((valid hz).tube t ht) (speed_tube hz)).trans
    ((mul_le_mul_of_nonneg_left (speed_limit.2 z hz t ht) (by norm_num : (0:ℝ) ≤ 4000)).trans_eq
      (by ring))

/-- The offset needs the speed to finer precision than the desired offset.
For example, take s=(1+t)^2 and let t grow. -/
theorem recover_offset (n : ℕ) (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    let c := coeff (fun z => iterate n z s) n
    let p := coeff (fun z => z • F (iterate n z s)) n
    ‖arcTerm t n - t • c + Real.log (1+t) • p - coeff offset n‖ ≤
      (allowance t + (8*t+32000*Real.log (1+t))/(1+s))/2^n := by
  have d : D ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num)
  have a := (arc_holo ht).sub (speed_holo.const_smul t)
  have b := pull_holo.const_smul (Real.log (1+t))
  have h := difference (a.add b) offset_holo (fun z hz => offset_limit.2 z hz t ht) n
  rw [coeff, iteratedDeriv_add (a.analyticAt d).contDiffAt (b.analyticAt d).contDiffAt,
    iteratedDeriv_sub ((arc_holo ht).analyticAt d).contDiffAt
      ((speed_holo.const_smul t).analyticAt d).contDiffAt,
    iteratedDeriv_const_smul_field,iteratedDeriv_const_smul_field,smul_add,smul_sub,
    smul_comm _ t,smul_comm _ (Real.log (1+t))] at h
  change ‖coeff (arc t) n-t • coeff speed n+Real.log (1+t) • coeff pull n-coeff offset n‖ ≤ _ at h
  rw [finite_arc n ht] at h
  obtain ⟨u,v⟩ := recover_speed n hs
  have pl := Real.log_nonneg (show 1 ≤ 1+t by linarith)
  let c := coeff (fun z => iterate n z s) n
  let p := coeff (fun z => z • F (iterate n z s)) n
  let x := arcTerm t n-t • coeff speed n+Real.log (1+t) • coeff pull n-coeff offset n
  dsimp only
  rw [show arcTerm t n-t • c+Real.log (1+t) • p-coeff offset n =
    x-t • (c-coeff speed n)+Real.log (1+t) • (p-coeff pull n) by
      unfold x; rw [smul_sub,smul_sub]; abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg pl]
  exact (add_le_add (add_le_add h (mul_le_mul_of_nonneg_left u ht))
    (mul_le_mul_of_nonneg_left v pl)).trans_eq (by ring)

theorem direct {μ : ℝ} (p : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1) (ht : 0 ≤ t) (N : ℕ) :
    let term := fun n => (μ:ℂ)^n • arcTerm t n
    HasSum term ((p.x t:ℂ),(p.y t:ℂ)) ∧
    |p.base t-2*(∑ n ∈ Finset.range N, term n).1.re| ≤ 4*(1+10*t)/2^N := by
  have e : arc t μ = ((p.x t:ℂ),(p.y t:ℂ)) := real_position p hm hμ ht
  have bound (z : ℂ) (hz : z ∈ D) : ‖arc t z‖ ≤ 1+10*t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=t) (C:=10) (f:=velocity z) (fun s hs => by
        rw [uIoc_of_le ht] at hs; exact (valid hz).reg.bound s hs.1.le)
    rw [sub_zero,abs_of_nonneg ht] at h
    exact (norm_add_le _ _).trans (add_le_add (by simp [start,Prod.norm_def]) h)
  have s := series (arc_holo ht) (physical hm hμ)
  have r := remainder (arc_holo ht) bound (z:=μ)
    (by simpa [Complex.norm_real,abs_of_pos hm]) N
  rw [e] at r s
  simp only [trunc,fun n => finite_arc n ht] at s r
  refine ⟨s,?_⟩
  have l := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans r)
  rw [Prod.fst_sub,Complex.sub_re,Complex.ofReal_re] at l
  rw [p.base_eq ht,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def baseSum (μ t : ℝ) (N : ℕ) : ℝ :=
  2*(∑ n ∈ Finset.range N, (μ:ℂ)^n • arcTerm t n).1.re

/-- Split a width budget between series truncation and numerical evaluation
of the finite sum. The latter is a hypothesis, not a cost bound. -/
theorem launch_query {μ : ℝ} (hm : 0 < μ) (hμ : μ ≤ 1) (ht : 0 ≤ t)
    (k p : ℕ) (hk : 1+t ≤ 2^k) :
    let r := (2^(p+1):ℝ)⁻¹
    let center := baseSum μ t (k+p+8)
    (∃ x v, Launch μ (Ici 0) x v) ∧
    ∀ a : ℝ, |center-a| ≤ r/2 →
      (a+r)-(a-r) ≤ (2^p:ℝ)⁻¹ ∧
      ∀ x v, Launch μ (Icc 0 t) x v → separation (x t 0) (x t 1) ∈ Icc (a-r) (a+r) := by
  obtain ⟨f⟩ := exists_flight hm hμ
  have hf : Launch μ (Ici 0) f.position f.velocity :=
    ⟨f.solves hm, by simp [Flight.position,f.x0,f.y0], by simp [Flight.velocity,f.u0,f.v0]⟩
  have h : |f.base t-baseSum μ t (k+p+8)| ≤ (2^(p+1):ℝ)⁻¹/2 := by
    apply (direct f hm hμ ht (k+p+8)).2.trans
    rw [pow_add,pow_add,pow_succ (2:ℝ) p]
    field_simp
    linarith
  refine ⟨⟨_,_,hf⟩,fun a ha => ⟨?_,fun x v hx => ?_⟩⟩
  · rw [pow_succ]
    field_simp
    linarith
  · rw [base_unique hx hf ht]
    change f.base t ∈ _
    exact ⟨by linarith [abs_le.mp h,abs_le.mp ha],by linarith [abs_le.mp h,abs_le.mp ha]⟩

end ThreeBody.Escape.Coupling
