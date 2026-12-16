module

public import ThreeBody.DeformRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scattering data are read from entries (0,0), (1,0), (1,1).
The conversion from log(1+5t) to log(1+t) matters for the offset. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Filter Topology Metric

inductive Readout : (ℝ → ℂ) → ℂ → ℂ → ℂ → Prop
  | const (a : ℂ) (ha : a ∈ K) : Readout (fun _ => a) a 0 0
  | bias : Readout (atom 1 0) 0 1 0
  | log : Readout (atom 1 1) 0 0 1
  | rest (j k : ℕ) : Readout (atom (j+2) k) 0 0 0
  | add {f g a b l x y z} : Readout f a b l → Readout g x y z →
      Readout (fun t => f t + g t) (a+x) (b+y) (l+z)
  | scale (c : ℂ) (hc : c ∈ K) {f a b l} : Readout f a b l →
      Readout (fun t => c * f t) (c*a) (c*b) (c*l)
  | congr {f g a b l} : Readout f a b l → (∀ t ≥ 0, f t = g t) → Readout g a b l

theorem Rows.read {f : ℝ → ℂ} {n : ℕ} (h : Rows 0 n f) : ∃ a b l, Readout f a b l := by
  induction h with
  | const a ha => exact ⟨_,_,_,.const a ha⟩
  | row j k hj hk =>
    match j with
    | 0 => omega
    | 1 =>
      rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
      · exact ⟨_,_,_,.bias⟩
      · exact ⟨_,_,_,.log⟩
    | j+2 => exact ⟨_,_,_,.rest j k⟩
  | add _ _ x y =>
    obtain ⟨_,_,_,hx⟩ := x
    obtain ⟨_,_,_,hy⟩ := y
    exact ⟨_,_,_,hx.add hy⟩
  | scale c hc _ x =>
    obtain ⟨_,_,_,hx⟩ := x
    exact ⟨_,_,_,hx.scale c hc⟩
  | congr _ e x =>
    obtain ⟨_,_,_,hx⟩ := x
    exact ⟨_,_,_,hx.congr e⟩

theorem Readout.field {f : ℝ → ℂ} {a b l : ℂ} (h : Readout f a b l) :
    a ∈ K ∧ b ∈ K ∧ l ∈ K := by
  induction h with
  | const a ha => exact ⟨ha,K.zero_mem,K.zero_mem⟩
  | bias | log | rest => simp
  | add _ _ x y =>
    exact ⟨K.add_mem x.1 y.1,K.add_mem x.2.1 y.2.1,K.add_mem x.2.2 y.2.2⟩
  | scale _ hc _ x =>
    exact ⟨K.mul_mem hc x.1,K.mul_mem hc x.2.1,K.mul_mem hc x.2.2⟩
  | congr _ _ x => exact x

private theorem top : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
private theorem big : Tendsto (fun t : ℝ => 1+5*t) atTop atTop :=
  top.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<5))

private theorem small (j k : ℕ) :
    Tendsto (fun t => atom (j+1) k t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log (1+5*t)^k/(1+5*t)^(j+1)) atTop (𝓝 0) := by
    have e := (Real.isLittleO_pow_log_id_atTop (n:=k)).tendsto_div_nhds_zero.comp big
    cases j with
    | zero => simpa [Function.comp_def] using e
    | succ j =>
      simpa [Function.comp_def, div_div,pow_succ,mul_comm,mul_assoc,mul_left_comm] using
        e.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero j)).comp big)
  simpa [Function.comp_def,atom,S,U] using (Complex.continuous_ofReal.tendsto _).comp h

def Asymptotic (f : ℝ → ℂ) (a b l : ℂ) :=
  Tendsto (fun t => U t*f t-U t*a-S t*l) atTop (𝓝 b)

theorem Readout.limit {f : ℝ → ℂ} {a b l : ℂ} (h : Readout f a b l) :
    Asymptotic f a b l := by
  unfold Asymptotic
  induction h with
  | const a => simp
  | bias =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [atom,mul_inv_cancel₀ (nz ht)]
  | log =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [atom,mul_div_cancel₀ _ (nz ht)]
  | rest j k =>
    apply (small j k).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [atom,mul_zero,sub_zero,pow_succ]
    have := nz ht
    field_simp
  | add _ _ x y => exact (x.add y).congr' (Eventually.of_forall fun _ => by ring)
  | scale c _ _ x => exact (x.const_mul c).congr' (Eventually.of_forall fun _ => by ring)
  | congr _ e x =>
    apply x.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [e t ht]

private theorem unique {f : ℝ → ℂ} {a b l x y z : ℂ}
    (h : Asymptotic f a b l) (g : Asymptotic f x y z) : a = x ∧ b = y ∧ l = z := by
  have e : Tendsto (fun t => U t*(x-a)+S t*(z-l)) atTop (𝓝 (b-y)) :=
    (Tendsto.sub h g).congr' (Eventually.of_forall fun _ => by ring)
  have inv : Tendsto (fun t => (U t)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def,U] using (Complex.continuous_ofReal.tendsto _).comp
      big.inv_tendsto_atTop
  have r := (e.mul inv).sub ((small 0 1).mul_const (z-l))
  have ax : a = x := by
    rw [mul_zero,zero_mul,sub_zero] at r
    have s := tendsto_nhds_unique_of_eventuallyEq r (tendsto_const_nhds (x:=x-a)) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simp only [atom,zero_add,pow_one]
      have := nz ht
      field_simp
      ring)
    exact (sub_eq_zero.mp s.symm).symm
  subst x
  simp only [sub_self,mul_zero,zero_add] at e
  have sinv : Tendsto (fun t => (S t)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def,S] using (Complex.continuous_ofReal.tendsto _).comp
      (Real.tendsto_log_atTop.comp big).inv_tendsto_atTop
  have sl := e.mul sinv
  rw [mul_zero] at sl
  have lz : l = z := by
    have s := tendsto_nhds_unique_of_eventuallyEq sl (tendsto_const_nhds (x:=z-l)) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have : S t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
      field_simp)
    exact (sub_eq_zero.mp s.symm).symm
  subst z
  simp only [sub_self,mul_zero] at e
  exact ⟨rfl,sub_eq_zero.mp (tendsto_nhds_unique e tendsto_const_nhds),rfl⟩

private theorem log_ratio :
    Tendsto (fun t => S t-↑(Real.log (1+t))) atTop (𝓝 (↑(Real.log 5):ℂ)) := by
  have h : Tendsto (fun t : ℝ => (1+5*t)/(1+t)) atTop (𝓝 5) := by
    have e := (top.const_div_atTop 4).const_sub 5
    rw [sub_zero] at e
    apply e.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    field_simp
    ring
  apply ((Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuousAt_log (by norm_num : (5:ℝ) ≠ 0)).tendsto.comp h)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,S,Real.log_div (by positivity : 1+5*t ≠ 0)
    (by positivity : 1+t ≠ 0),Complex.ofReal_sub]

private theorem bias_limit (n : ℕ) :
    Tendsto (fun t => coeff (path t) n - t • coeff flow.speed n +
      Real.log (1+t) • coeff flow.pull n) atTop (𝓝 (coeff flow.offset n)) := by
  have r : Tendsto (fun t => allowance t / 2^n) atTop (𝓝 0) := by
    have h := (top.const_div_atTop 2).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top)
    simpa [allowance,Function.comp_def,add_div] using (h.const_mul 48000).div_const (2^n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have a := (path_holo ht).sub (flow.speed_holo.const_smul t)
  have b := flow.pull_holo.const_smul (Real.log (1+t))
  have h := difference (a.add b) flow.offset_holo (fun z hz => flow.offset_limit.2 z hz t ht) n
  rw [coeff,iteratedDeriv_add (a.analyticAt zero_mem).contDiffAt (b.analyticAt zero_mem).contDiffAt,
    iteratedDeriv_sub ((path_holo ht).analyticAt zero_mem).contDiffAt
      ((flow.speed_holo.const_smul t).analyticAt zero_mem).contDiffAt,
    iteratedDeriv_const_smul_field,iteratedDeriv_const_smul_field,smul_add,smul_sub,
    smul_comm _ t,smul_comm _ (Real.log (1+t))] at h
  exact h

def value (p : Axis) (f : ℂ → V) (n : ℕ) := p (target^n • coeff f n)

/-- The coefficients in the three surviving slots determine all three
scattering series. No infinite-time evaluation of a row is needed. -/
theorem extract (p : Axis) (n : ℕ) {a b l : ℂ} (h : Readout (term p n) a b l) :
    value p flow.speed n = 5*a ∧ value p flow.pull n = -l ∧
    value p flow.offset n = a+b+↑(Real.log 5)*l := by
  let c := value p flow.speed n
  let q := value p flow.pull n
  let A := value p flow.offset n
  have e : Asymptotic (term p n) (c/5) (A-c/5+↑(Real.log 5)*q) (-q) := by
    have g := (p.continuous.tendsto _).comp ((bias_limit n).const_smul (target^n))
    apply ((g.sub_const (c/5)).add (log_ratio.mul_const q)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [term,mul_div_cancel₀ _ (nz ht)]
    simp only [Function.comp_apply,smul_add,smul_sub,smul_comm (target^n) t,
      smul_comm (target^n) (Real.log (1+t)),map_add,map_sub,p.map_smul_of_tower,
      Complex.real_smul,c,q,value,U]
    push_cast
    ring
  obtain ⟨u,v,r⟩ := unique h.limit e
  change c = _ ∧ q = _ ∧ A = _
  rw [u,v,r]
  exact ⟨by ring,by ring,by ring⟩

theorem algebraic_scattering (n : ℕ) (p : Axis) (hp : p = xAxis ∨ p = yAxis) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ l ∈ K, Readout (term p n) a b l ∧
      value p flow.speed n = 5*a ∧ value p flow.pull n = -l ∧
      value p flow.offset n = a+b+↑(Real.log 5)*l := by
  have r : Known n (coord p) := by
    rcases hp with rfl|rfl
    · exact (all_orders n).1
    · exact (all_orders n).2
  obtain ⟨a,b,l,h⟩ := (finite_rows p n r).read
  exact ⟨a,h.field.1,b,h.field.2.1,l,h.field.2.2,h,extract p n h⟩

theorem scattering_tail (N : ℕ) :
    ‖speed 1-trunc flow.speed target N‖ ≤ 40*(3/4)^N ∧
    ‖pull 1-trunc flow.pull target N‖ ≤ 4*(3/4)^N ∧
    ‖offset 1-trunc flow.offset target N‖ ≤ 384004*(3/4)^N := by
  have b (z : ℂ) (hz : z ∈ D) : ‖flow.pull z‖ ≤ 1 := by
    have l := flow.speed_limit.1.tendsto_at hz
    have a : Close z (flow.speed z) 1 :=
      ⟨le_of_tendsto (l.fst_nhds.sub_const _).norm ((eventually_ge_atTop (0:ℝ)).mono
        fun _ ht => ((validLim hz).near _ ht).1),
       le_of_tendsto (l.snd_nhds.sub_const _).norm ((eventually_ge_atTop (0:ℝ)).mono
        fun _ ht => ((validLim hz).near _ ht).2)⟩
    obtain ⟨_,x,y⟩ := bounds hz ⟨zero_le_one,le_rfl⟩ a
    change ‖w z • F (flow.speed z)‖ ≤ 1
    rw [Prod.norm_def,Prod.smul_fst,Prod.smul_snd]
    exact max_le (by linarith) (by linarith)
  rw [← at_infinity.1,← at_infinity.2.1,← at_infinity.2.2]
  exact ⟨(tail_at_target flow.speed_holo (fun _ hz => (flow.speed_safe hz).size) N).trans_eq
    (by norm_num), (tail_at_target flow.pull_holo b N).trans_eq (by norm_num),
    (tail_at_target flow.offset_holo (fun _ h => flow.offset_bound h) N).trans_eq (by norm_num)⟩

/-- Direct power-log truncation for any solution of the actual launch. -/
theorem distance {t : ℝ} (ht : 0 ≤ t) (N : ℕ) {x v : Path 3}
    (hx : Launch 1 (Set.Icc 0 t) x v) :
    |separation (x t 0) (x t 1) -
      2*(U t * ∑ n ∈ Finset.range N, term xAxis n t).re| ≤
      8*(1+10*t)*(3/4)^N := by
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have hf : Launch 1 (Set.Ici 0) f.position f.velocity :=
    ⟨f.solves one_pos,by simp [Flight.position,f.x0,f.y0],by simp [Flight.velocity,f.u0,f.v0]⟩
  have e : U t * ∑ n ∈ Finset.range N, term xAxis n t = (trunc (path t) target N).1 := by
    rw [Finset.mul_sum,trunc,← show ∀ u, xAxis u = u.1 from fun _ => rfl,map_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ (nz ht)
  have b := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans (predict f ht N).2)
  rw [Prod.fst_sub,Complex.sub_re,Complex.ofReal_re] at b
  rw [base_unique hx hf ht,e]
  change |f.base t - _| ≤ _
  rw [f.base_eq ht,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- An integer truncation check, leaving half of the radius for the
finite power-log evaluation. -/
theorem query {t : ℝ} (ht : 0 ≤ t) (k p N : ℕ) (hk : 1+t ≤ 2^k)
    (budget : 320 * 2^(k+p) * 3^N ≤ 4^N) (a : ℝ)
    (eval : |2*(U t * ∑ n ∈ Finset.range N, term xAxis n t).re - a| ≤ (2^(p+2):ℝ)⁻¹) :
    let r := (2^(p+1):ℝ)⁻¹
    (a+r)-(a-r) ≤ (2^p:ℝ)⁻¹ ∧
    ∀ x v, Launch 1 (Set.Icc 0 t) x v → separation (x t 0) (x t 1) ∈ Set.Icc (a-r) (a+r) := by
  have cut : 8*(1+10*t)*(3/4)^N ≤ (2^(p+2):ℝ)⁻¹ := by
    have b : (320:ℝ) * 2^(k+p) * 3^N ≤ 4^N := by exact_mod_cast budget
    apply le_trans (b:=8*(10*2^k)*(3/4)^N)
    · gcongr
      linarith
    rw [pow_add] at b
    rw [div_pow,pow_add]
    field_simp
    linarith
  have half : (2^(p+1):ℝ)⁻¹ = 2*(2^(p+2):ℝ)⁻¹ := by
    rw [pow_succ _ (p+1)]
    field_simp
  refine ⟨?_,fun x v hx => ?_⟩
  · rw [pow_succ]
    field_simp
    linarith
  · have err := abs_le.mp ((distance ht N hx).trans cut)
    exact ⟨by linarith [abs_le.mp eval],by linarith [abs_le.mp eval]⟩

end ThreeBody.Escape.Coupling.Deform
