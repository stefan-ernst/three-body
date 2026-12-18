module

public import ThreeBody.ReturnAmplify
import Mathlib.Tactic.Positivity

/-! TB-98. Converse: sample shrinking neighborhoods in an additive
chart by density. The observables are just the linear part of the
reader, even when the reader itself is nonlinear. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set

variable {M : Set Z} {S : M → M} {x : M} {K : Five → M} {Q : Z → Five}
  {R : Rotation S x} {r : ℝ} {u v : Five} {i j : ℕ → ℕ}

namespace Landing
variable (l : Landing x K Q)
include l

theorem projection :
    HasFDerivAt (observe (fderiv ℝ Q x.val) x ∘ point K)
      (ContinuousLinearMap.id ℝ Five) 0 := by
  have base : point K 0 = x.val := congrArg Subtype.val l.start
  have read : AnalyticAt ℝ Q (point K 0) := base.symm ▸ l.read
  have inv : Q ∘ point K =ᶠ[𝓝 0] id := l.left
  have der := (read.differentiableAt.hasFDerivAt.comp 0 l.hol.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (0:Five)).congr_of_eventuallyEq inv)
  rw [base] at der
  have d : HasFDerivAt (observe (fderiv ℝ Q x.val) x) (fderiv ℝ Q x.val) (point K 0) := by
    rw [base]; exact observe_deriv _ _
  rw [← der]
  exact d.comp 0 l.hol.differentiableAt.hasFDerivAt

theorem cut (S : M → M) : Cut S x (fderiv ℝ Q x.val) := by
  let e := Fintype.equivFin Coord
  let A : Z →L[ℝ] (Fin (Fintype.card Coord) → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  have h : AnalyticAt ℝ (point K) (Q x.val) := by
    rw [show Q x.val = 0 from l.zero]; exact l.hol
  let c (z : Z) := A (z - point K (Q z))
  refine ⟨_,c,(A.analyticAt _).comp (f := fun z => z - point K (Q z))
    (analyticAt_id.sub (h.comp l.read)),?_,?_⟩
  · filter_upwards [l.right] with y hy
    intro _ _
    change K (Q y.val) = y at hy
    simp [c,point,hy]
  intro w hw hc
  have d := A.hasFDerivAt.comp x.val ((hasFDerivAt_id (𝕜 := ℝ) x.val).sub
    (h.differentiableAt.hasFDerivAt.comp x.val l.read.differentiableAt.hasFDerivAt))
  change fderiv ℝ (A ∘ (id - point K ∘ Q)) x.val w = 0 at hc
  rw [d.fderiv] at hc
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,hw,map_zero,sub_zero] at hc
  funext j
  have eq : w (e.symm (e j)) = 0 := congrFun hc (e j)
  simpa only [Equiv.symm_apply_apply,Pi.zero_apply] using eq

end Landing

namespace LocalLaw
variable (a : LocalLaw R K Q r)
include a

theorem diagonal : ∃ d, Diagonal S x (fderiv ℝ Q x.val) d := by
  let P := fderiv ℝ Q x.val
  let F := observe P x ∘ point K
  have zero : F 0 = 0 := by simp [F,point,a.chart.start,observe_zero]
  have hol : AnalyticAt ℝ F 0 := by
    have h : AnalyticAt ℝ (observe P x) (point K 0) := by
      rw [point,a.chart.start]; exact observe_hol _ _
    exact h.comp a.chart.hol
  have inj : Function.Injective (fderiv ℝ F 0) := by
    rw [show fderiv ℝ F 0 = _ from a.chart.projection.fderiv]
    exact Function.injective_id
  obtain ⟨B,b,left⟩ := immersion_readout hol inj
  have b0 : B 0 = 0 := by simpa only [zero] using left.self_of_nhds
  rw [zero] at b
  have hf : AnalyticAt ℝ F ((2:ℝ)⁻¹ • B 0) := by simpa [b0] using hol
  refine ⟨fun z => F ((2:ℝ)⁻¹ • B z),hf.comp (f := fun z => (2:ℝ)⁻¹ • B z)
    (analyticAt_const.fun_smul b),?_⟩
  have t := a.chart.reader.tendsto
  rw [a.chart.zero] at t
  have add := t.add t
  rw [zero_add] at add
  filter_upwards [a.chart.right,t.eventually (ball_mem_nhds _ a.pos),add.eventually left]
    with y inv small eq
  rintro k rfl
  let w := readAt Q (S^[k] x)
  have move : S^[k+k] x = K (w+w) := by
    rw [Function.iterate_add_apply,← R.shift k,← a.add w small w small,show K w = _ from inv]
  rw [move,show B (observe P x (K (w+w)).val) = w+w from eq,← two_smul ℝ,
    inv_smul_smul₀ two_ne_zero]
  exact congrArg (fun y : M => observe P x y.val) inv

private def Approach (S : M → M) (x : M) (K : Five → M) (i : ℕ → ℕ) (u : Five) : Prop :=
  ∃ b : ℕ → Five, Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n => (2:ℝ)^n • b n) atTop (𝓝 u) ∧
    ∀ᶠ n in atTop, S^[i n] x = K (b n)

private theorem approach (u : Five) : ∃ i, Approach S x K i u := by
  let b (n : ℕ) := ((2:ℝ)^n)⁻¹ • u
  have t : Tendsto b atTop (𝓝 0) := by
    simpa only [b,inv_pow,zero_smul] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num)).smul (tendsto_const_nhds (x := u))
  have k := a.chart.cont.tendsto.comp t
  rw [a.chart.start] at k
  have near := a.chart.right.and
    ((continuous_subtype_val.tendsto x).eventually a.chart.read.eventually_analyticAt)
  have hit : ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, K (readAt Q (S^[l] x)) = S^[l] x ∧
      dist ((2:ℝ)^n • readAt Q (S^[l] x)) u < 1/((n:ℝ)+1) := by
    filter_upwards [k.eventually (eventually_eventually_nhds.mpr near),t.eventually a.chart.left]
      with n hn left
    have c : ContinuousAt (readAt Q : M → Five) (K (b n)) :=
      hn.self_of_nhds.2.continuousAt.comp continuous_subtype_val.continuousAt
    have sc := (tendsto_const_nhds (x := (2:ℝ)^n)).smul c.tendsto
    rw [left,show (2:ℝ)^n • b n = u from smul_inv_smul₀ (by positivity) u] at sc
    obtain ⟨l,hl,small⟩ := R.orbit.mem_nhds (hn.and (sc.eventually
      (ball_mem_nhds u (by positivity : (0:ℝ) < 1/((n:ℝ)+1)))))
    exact ⟨l,hl.1,small⟩
  obtain ⟨f,hf,hit'⟩ := eventually_iff_exists_mem.mp hit
  choose! j hj using hit'
  let z (n) := readAt Q (S^[j n] x)
  have e : ∀ᶠ n in atTop, K (z n) = S^[j n] x ∧
      dist ((2:ℝ)^n • z n) u < 1/((n:ℝ)+1) := by
    filter_upwards [hf] with n hn
    exact hj n hn
  have lim : Tendsto (fun n => (2:ℝ)^n • z n) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (e.mono fun _ h => h.2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨j,z,?_,lim,e.mono fun _ h => h.1.symm⟩
  have s := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).smul lim
  rw [zero_smul] at s
  exact s.congr' (Eventually.of_forall fun n => by
    change (2:ℝ)⁻¹^n • (2:ℝ)^n • z n = z n
    rw [inv_pow,inv_smul_smul₀ (by positivity)])

private theorem sum (hi : Approach S x K i u) (hj : Approach S x K j v) :
    Approach S x K (fun n => i n + j n) (u+v) := by
  obtain ⟨b,hb,tb,eb⟩ := hi
  obtain ⟨c,hc,tc,ec⟩ := hj
  refine ⟨fun n => b n+c n,by simpa using hb.add hc,by simpa [smul_add] using tb.add tc,?_⟩
  filter_upwards [eb,ec,hb.eventually (ball_mem_nhds _ a.pos),
    hc.eventually (ball_mem_nhds _ a.pos)] with n e f h k
  rw [Function.iterate_add_apply,← R.shift,e,f,a.add _ h _ k]

private theorem ray (hi : Approach S x K i u) : Ray S x (fderiv ℝ Q x.val) i u := by
  obtain ⟨b,hb,tb,eb⟩ := hi
  have k := a.chart.cont.tendsto.comp hb
  rw [a.chart.start] at k
  refine ⟨k.congr' (eb.mono fun _ h => h.symm),?_⟩
  have lim := (hasFDerivWithinAt_univ.mpr a.chart.projection).lim hb
    (Eventually.of_forall fun _ => mem_univ _) tb
  simp only [Function.comp_apply,zero_add,point,a.chart.start,observe_zero,sub_zero,
    ContinuousLinearMap.id_apply] at lim
  exact lim.congr' (eb.mono fun n e => by simp only [e])

theorem pairs : Pairs S x (fderiv ℝ Q x.val) := by
  intro u v
  obtain ⟨i,hi⟩ := a.approach u
  obtain ⟨j,hj⟩ := a.approach v
  exact ⟨i,j,a.ray hi,a.ray hj,a.ray (a.sum hi hj),a.ray (a.sum hi hi)⟩

end LocalLaw
end ThreeBody.ReturnRows
