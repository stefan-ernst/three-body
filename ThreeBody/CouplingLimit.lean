module

public import ThreeBody.CouplingPicard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded Bielecki weight gives a contraction on the entire future.
The large constant is for existence, not a proposed stopping rule. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Set Filter Topology Metric MeasureTheory

variable {z : ℂ} {t : ℝ} {u v : ℝ → V}

private def W (t : ℝ) := Real.exp (8000*(t/(1+t)))

private theorem weight (ht : 0 ≤ t) : 1 ≤ W t ∧ W t ≤ Real.exp 8000 := by
  unfold W
  exact ⟨Real.one_le_exp (by positivity), Real.exp_le_exp.mpr (by linarith [(frac ht).2])⟩

private theorem derivW (ht : 0 ≤ t) : HasDerivAt W (8000*W t/(1+t)^2) t := by
  have d := hasDerivAt_id' t
  apply (((d.fun_div (d.const_add 1) (by positivity)).const_mul 8000).exp).congr_deriv
  unfold W
  ring

private theorem contract (hu : Regular u) (hv : Regular v) (hz : z ∈ D)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ t ≥ 0, ‖u t-v t‖ ≤ b*W t) (ht : 0 ≤ t) :
    ‖step z u t-step z v t‖ ≤ (b/2)*W t := by
  have mono := increasing (fun _ hs => derivW hs) (fun s hs => by unfold W; positivity)
  have p (s : ℝ) (hs : 0 ≤ s) : ‖pos u s-pos v s‖ ≤ b*W s := by
    rw [pos, pos, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), prim, prim, ← intervalIntegral.integral_sub
        (onArc hu.cont le_rfl hs) (onArc hv.cont le_rfl hs)]
    have i := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=s) (C:=b*W s) (f:=fun x => u x-v x) (fun x hx => by
        rw [uIoc_of_le hs] at hx
        exact (h x hx.1.le).trans (mul_le_mul_of_nonneg_left (mono hx.1.le hs hx.2) hb))
    rw [sub_zero, abs_of_nonneg hs] at i
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [mul_nonneg hb (zero_le_one.trans (weight hs).1)]
  let g (s : ℝ) := b/2 * (8000*W s/(1+s)^2)
  have a (s : ℝ) (hs : 0 ≤ s) : ‖acc z u s - acc z v s‖ ≤ g s := by
    rw [acc, acc, ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have l := (forceLip (hu.safe s hs) (hv.safe s hs)).trans
      (mul_le_mul_of_nonneg_left (p s hs) (by norm_num))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (normD hz) l (norm_nonneg _) (by norm_num))
      (by positivity : 0 ≤ ((1+s)^2)⁻¹)).trans_eq (by unfold g; ring)
  have ig : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    unfold g W
    fun_prop (disch := intro s hs; have := hs.1; positivity)
  rw [step,step,add_sub_add_left_eq_sub,prim,prim, ← intervalIntegral.integral_sub
    (onArc (hu.cont_acc z) le_rfl ht) (onArc (hv.cont_acc z) le_rfl ht)]
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun s hs => a s hs.1.le) ig).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => b/2*W s)
    (fun s hs => (derivW (by rw [uIcc_of_le ht] at hs; exact hs.1)).const_mul _) ig]
  exact sub_le_self _ (by unfold W; positivity)

private def budget (n : ℕ) := 20*(1/2:ℝ)^n

private theorem converge (t : ℝ) : Tendsto (fun n => budget n*t) atTop (𝓝 0) := by
  simpa [budget] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 20).mul_const t

section
variable {g : ℂ → ℂ} {a : ℂ → V} {I : ℕ → ℂ → ℝ → V}
  (small : ∀ {z}, z ∈ D → g z ∈ D) (reg : ∀ n, ∀ z ∈ D, Regular (I n z))
  (next : ∀ n z t, I (n+1) z t = a z + prim (acc (g z) (I n z)) t)
include small reg next

private theorem close (hz : z ∈ D) (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n)
    (ht : 0 ≤ t) : ‖I m z t-I n z t‖ ≤ budget k*W t := by
  induction k generalizing m n t with
  | zero =>
    apply (norm_sub_le _ _).trans
    simp only [budget,pow_zero,mul_one]
    linarith [(reg m z hz).bound t ht, (reg n z hz).bound t ht, (weight ht).1]
  | succ k ih =>
    cases m <;> cases n <;> try omega
    rename_i m n
    rw [show budget (k+1) = budget k/2 by unfold budget; rw [pow_succ]; ring]
    rw [next,next,add_sub_add_left_eq_sub]
    simpa only [step,add_sub_add_left_eq_sub] using
      contract (reg m z hz) (reg n z hz) (small hz) (b:=budget k) (by unfold budget; positivity)
      (fun _ hs => ih m n (by omega) (by omega) hs) ht

theorem picard_uniform :
    TendstoUniformlyOn (fun n (x : ℂ × ℝ) => I n x.1 x.2)
      (fun x => limUnder atTop fun n => I n x.1 x.2) atTop (D ×ˢ ray) := by
  apply uniform_limit
  rw [uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := ((converge (Real.exp 8000)).eventually (gt_mem_nhds hε)).exists
  refine ⟨k, fun m hm n hn x hx => ?_⟩
  rw [dist_eq_norm]
  exact ((close small reg next hx.1 k m n hm hn hx.2).trans
    (mul_le_mul_of_nonneg_left (weight hx.2).2 (by unfold budget; positivity))).trans_lt hk

theorem picard_fixed (hz : z ∈ D) (hu : Regular u)
    (lim : ∀ s ≥ 0, Tendsto (fun n => I n z s) atTop (𝓝 (u s))) (ht : 0 ≤ t) :
    u t = a z + prim (acc (g z) u) t := by
  have h (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : ‖I k z s-u s‖ ≤ budget k*W s :=
    le_of_tendsto ((tendsto_const_nhds (x:=I k z s)).sub (lim s hs)).norm
      ((eventually_ge_atTop k).mono fun n hn => close small reg next hz k k n le_rfl hn hs)
  have l := ((lim t ht).comp (tendsto_add_atTop_nat 1)).sub_const (a z + prim (acc (g z) u) t)
  have e := le_of_tendsto_of_tendsto l.norm ((converge (W t)).div_const 2)
    (Eventually.of_forall fun k => by
      dsimp only [Function.comp_apply]
      rw [mul_div_right_comm,next,add_sub_add_left_eq_sub]
      simpa only [step,add_sub_add_left_eq_sub] using
        contract (reg k z hz) hu (small hz) (b:=budget k) (by unfold budget; positivity) (h k) ht)
  rw [zero_div] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

end

theorem uniform :
    TendstoUniformlyOn (fun n (x : ℂ × ℝ) => iterate n x.1 x.2)
      (fun x => velocity x.1 x.2) atTop (D ×ˢ ray) :=
  picard_uniform (I:=iterate) (a:=fun _ => free) (g:=id) (fun h => h)
    (fun n _ hz => (good n hz).reg) (fun _ _ _ => rfl)

theorem iter_limit (hz : z ∈ D) (ht : 0 ≤ t) :
    Tendsto (fun n => iterate n z t) atTop (𝓝 (velocity z t)) :=
  uniform.tendsto_at (x:=(z,t)) ⟨hz,ht⟩

theorem tube_limit {α : Type} {l : Filter α} [l.NeBot] {f : α → V} {a : V}
    (h : Tendsto f l (𝓝 a)) (b : ∀ᶠ i in l, Tube (f i)) : Tube a :=
  ⟨le_of_tendsto (h.fst_nhds.sub_const 3).norm (b.mono fun _ hi => hi.1),
    le_of_tendsto (h.snd_nhds.sub_const 7).norm (b.mono fun _ hi => hi.2)⟩

theorem valid (hz : z ∈ D) : Good (velocity z) := by
  have a : TendstoUniformlyOn (fun n => iterate n z) (velocity z) atTop ray :=
    (uniform.comp (fun t => (z,t))).mono (fun _ ht => ⟨hz,ht⟩)
  exact ⟨a.continuousOn (Eventually.of_forall (fun n => (good n hz).cont)).frequently,
    fun _ ht => tube_limit (iter_limit hz ht) (Eventually.of_forall fun n => (good n hz).tube _ ht)⟩

theorem analytic_velocity (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => velocity z t) D := by
  have a : TendstoUniformlyOn (fun n z => iterate n z t) (fun z => velocity z t) atTop D :=
    (uniform.comp (fun z => (z,t))).mono (fun _ hz => ⟨hz,ht⟩)
  exact a.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n =>
    holo n t ht) isOpen_ball

theorem fixed (hz : z ∈ D) (ht : 0 ≤ t) : velocity z t = step z (velocity z) t :=
  picard_fixed (I:=iterate) (a:=fun _ => free) (g:=id) (fun h => h)
    (fun n _ h => (good n h).reg) (fun _ _ _ => rfl) hz (valid hz).reg
    (fun _ h => iter_limit hz h) ht

theorem identify (hz : z ∈ D) (hu : Regular u) (h : ∀ t ≥ 0, u t = step z u t)
    (ht : 0 ≤ t) : velocity z t = u t := by
  have b (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : ‖velocity z s-u s‖ ≤ budget k*W s := by
    induction k generalizing s with
    | zero =>
      apply (norm_sub_le _ _).trans
      simp only [budget,pow_zero,mul_one]
      linarith [(valid hz).reg.bound s hs,hu.bound s hs,(weight hs).1]
    | succ k ih =>
      rw [fixed hz hs,h s hs,show budget (k+1) = budget k/2 by unfold budget; rw [pow_succ]; ring]
      exact contract (valid hz).reg hu hz (by unfold budget; positivity) ih hs
  have e := ge_of_tendsto (converge (W t)) (Eventually.of_forall fun k => b k t ht)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

end ThreeBody.Escape.Coupling
