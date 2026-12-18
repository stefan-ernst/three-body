module

public import ThreeBody.ReturnReader
import Mathlib.Tactic.Linarith

/-! TB-98. Individual two-sided velocities, even at different centers, suffice.
Build the missing directions by local addition, then fill a ball
by doubling infinitesimal displacements, staying inside the germ. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set

variable {M : Set Z} {S : M → M} {x : M} {R : Rotation S x} {Q : Z → Five} {G : Five → Z}

def RowSpan (M : Set Z) (A : Z → Rows5) : Prop :=
  Submodule.span ℝ {u : Five | ∃ (γ : ℝ → M) (w : Z),
    HasDerivAt (fun t => (γ t).val) w 0 ∧ A (γ 0) w = u} = ⊤

private def Seen (x : M) (Q : Z → Five) (v : Five) : Prop :=
  ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧ HasDerivAt (fun t => Q (γ t)) v 0

theorem denseFrom (R : Rotation S x) (y : M) : DenseRange (fun i : ℕ => S^[i] y) := by
  let _ := R.group
  let _ := R.topological
  have surj : Function.Surjective (fun z : M => R.add z y) :=
    fun z => ⟨z-y,sub_add_cancel z y⟩
  have c : Continuous (fun z : M => R.add z y) := continuous_id.add continuous_const
  simpa only [Function.comp_def,R.shift] using! surj.denseRange.comp R.orbit c

namespace LocalSum
variable (a : LocalSum R Q)
include a

private theorem move {A : Z → Rows5} {p : Body → ℚ} {h : ℚ} {k : ℕ}
    (m : Mesh p h S k) (carry : Carries p h S A)
    (der : ∀ᶠ z in 𝓝 x.val, HasFDerivAt Q (A z) z)
    (γ : ℝ → M) (w : Z) (d : HasDerivAt (fun t => (γ t).val) w 0) :
    Seen x Q (A (γ 0) w) := by
  have along (i : ℕ) : ∃ v, HasDerivAt (fun t => (S^[i] (γ t)).val) v 0 ∧
      A (S^[i] (γ 0)) v = A (γ 0) w := by
    induction i with
    | zero => exact ⟨w,d,rfl⟩
    | succ i ih =>
      obtain ⟨v,dv,e⟩ := ih
      have vel : Velocity (S^[i] (γ 0)) v :=
        ⟨S^[i] ∘ γ,0,by simp,rfl,dv.hasDerivWithinAt⟩
      refine ⟨_,?_,by rw [Function.iterate_succ_apply']; exact (carry _ v vel).trans e⟩
      simpa only [Function.comp_def,m.step,Function.iterate_succ_apply'] using!
        (analyticStep m.safe (m.small _).le).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dv
  let _ := R.group
  let _ := R.topological
  have dense := denseFrom R (γ 0)
  have neg : Tendsto R.neg (𝓝 x) (𝓝 x) := by
    change Tendsto (fun y : M => -y) (𝓝 (0:M)) (𝓝 (0:M))
    simpa using (continuous_neg.tendsto (0:M))
  obtain ⟨U,hu,V,hv,ok⟩ := mem_nhds_prod_iff.mp a
  obtain ⟨i,hi,inv,dq⟩ := dense.mem_nhds ((eventually_eventually_nhds.mpr hu).and
    ((neg.eventually hv).and ((continuous_subtype_val.tendsto x).eventually der)))
  obtain ⟨v,dv,e⟩ := along i
  let δ := S^[i] ∘ γ
  have c : ContinuousAt δ 0 := tendsto_subtype_rng.mpr dv.continuousAt
  refine ⟨fun t => R.add (δ t) (R.neg (δ 0)),R.cancel _,c.add continuousAt_const,?_⟩
  rw [← e]
  apply ((dq.comp_hasDerivAt 0 dv).add_const (Q (R.neg (δ 0)))).congr_of_eventuallyEq
  filter_upwards [c.tendsto.eventually hi] with t ht
  exact ok (show (δ t,R.neg (δ 0)) ∈ U ×ˢ V from ⟨ht,inv⟩)

private theorem seen {A : Z → Rows5} {p : Body → ℚ} {h : ℚ} {k : ℕ}
    (m : Mesh p h S k) (carry : Carries p h S A)
    (der : ∀ᶠ z in 𝓝 x.val, HasFDerivAt Q (A z) z) (span : RowSpan M A) (u : Five) :
    Seen x Q u := by
  have mem : u ∈ Submodule.span ℝ {v : Five | ∃ (γ : ℝ → M) (w : Z),
      HasDerivAt (fun t => (γ t).val) w 0 ∧ A (γ 0) w = v} := by rw [span]; trivial
  induction mem using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨γ,w,d,rfl⟩ := hv
    exact a.move m carry der γ w d
  | zero => exact ⟨fun _ => x,rfl,continuousAt_const,hasDerivAt_const _ _⟩
  | add u v _ _ hu hv =>
    obtain ⟨γ,e,c,b⟩ := hu
    obtain ⟨δ,f,k,d'⟩ := hv
    have t := c.tendsto.prodMk_nhds k.tendsto
    rw [e,f] at t
    refine ⟨fun s => R.add (γ s) (δ s),by simp only [e,f,R.zero],
      R.joint.continuousAt.comp (f := fun s => (γ s,δ s)) (c.prodMk_nhds k),?_⟩
    exact (b.add d').congr_of_eventuallyEq (t.eventually a)
  | smul r u _ hu =>
    obtain ⟨γ,e,c,b⟩ := hu
    have s : HasDerivAt (fun t : ℝ => t*r) r 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const r
    refine ⟨fun t => γ (t*r),by simp [e],?_,b.scomp_of_eq 0 s (by simp)⟩
    exact (show ContinuousAt γ ((0:ℝ)*r) by simpa using c).comp
      (f := fun t => t*r) s.continuousAt

private theorem enlarge (back : AnalyticAt ℝ G 0) (center : G 0 = x.val)
    (decode : ∀ᶠ y in 𝓝 x, G (Q y.val) = y.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ n : ℕ, ‖(2:ℝ)^n • Q y.val‖ < r →
      ∃ z : M, G ((2:ℝ)^n • Q y.val) = z.val ∧ Q z.val = (2:ℝ)^n • Q y.val := by
  have diag : Tendsto (fun y => (y,y)) (𝓝 x) (𝓝 (x,x)) := tendsto_id.prodMk_nhds tendsto_id
  have dup := (R.joint.tendsto (x,x)).comp diag
  simp only [Function.uncurry_apply_pair,R.zero] at dup
  have near := diag.eventually a
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (near.and (dup.eventually decode))
  have t := back.continuousAt.tendsto
  rw [center] at t
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp (t.eventually (ball_mem_nhds _ he))
  refine ⟨r,hr,?_⟩
  filter_upwards [decode] with y inv
  intro n small
  induction n with
  | zero => simpa only [pow_zero,one_smul] using
      (show ∃ z : M, G (Q y.val) = z.val ∧ Q z.val = Q y.val from ⟨y,inv,rfl⟩)
  | succ n ih =>
    rw [pow_succ',mul_smul,norm_smul,Real.norm_ofNat] at small
    have hz : ‖(2:ℝ)^n • Q y.val‖ < r := by linarith
    obtain ⟨z,e,f⟩ := ih hz
    have close : G ((2:ℝ)^n • Q y.val) ∈ ball x.val ε := ok (mem_ball_zero_iff.mpr hz)
    rw [e] at close
    obtain ⟨sum,undo⟩ := sub (show z ∈ ball x ε from close)
    change Q (R.add z z) = Q z.val + Q z.val at sum
    rw [pow_succ',mul_smul,← f,two_smul,← sum]
    exact ⟨R.add z z,undo,rfl⟩

variable {A : Z → Rows5} {p : Body → ℚ} {h : ℚ} {k : ℕ}

theorem full [CompactSpace M] (zero : Q x.val = 0)
    (m : Mesh p h S k) (carry : Carries p h S A)
    (der : ∀ᶠ z in 𝓝 x.val, HasFDerivAt Q (A z) z)
    (span : RowSpan M A) (back : AnalyticAt ℝ G 0) (center : G 0 = x.val)
    (decode : ∀ᶠ y in 𝓝 x, G (Q y.val) = y.val) (hol : AnalyticAt ℝ Q x.val) :
    ∀ᶠ v in 𝓝 0, G v ∈ M ∧ Q (G v) = v := by
  obtain ⟨r,hr,grow⟩ := a.enlarge back center decode
  have t := back.continuousAt.tendsto
  rw [center] at t
  filter_upwards [ball_mem_nhds (0:Five) hr,back.eventually_analyticAt,
    t.eventually hol.eventually_analyticAt] with v hv bg hq
  obtain ⟨γ,e,c,b⟩ := a.seen m carry der span v
  let s (n : ℕ) := ((2:ℝ)^n)⁻¹
  have small : Tendsto s atTop (𝓝 0) := by
    simpa only [s,inv_pow] using! tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have lim : Tendsto (fun n : ℕ => (2:ℝ)^n • Q (γ (s n))) atTop (𝓝 v) := by
    have big : Tendsto (fun n : ℕ => ‖(2:ℝ)^n‖) atTop atTop := by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    have l := b.hasFDerivAt.lim 1 (c := fun n : ℕ => (2:ℝ)^n) big
    simpa [s,e,zero] using! l
  have visit := c.tendsto.comp small
  rw [e] at visit
  have closed := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace M)).isClosed
  have ev := (visit.eventually grow).and (lim.eventually (isOpen_ball.mem_nhds hv))
  have g := bg.continuousAt.tendsto.comp lim
  refine ⟨closed.mem_of_tendsto g ?_,tendsto_nhds_unique_of_eventuallyEq
    (hq.continuousAt.tendsto.comp g) lim ?_⟩
  · filter_upwards [ev] with n hn
    obtain ⟨z,ez,_⟩ := hn.1 n (mem_ball_zero_iff.mp hn.2)
    exact (show G ((2:ℝ)^n • Q ((γ ∘ s) n)) ∈ M by rw [ez]; exact z.property)
  filter_upwards [ev] with n hn
  obtain ⟨z,ez,eq⟩ := hn.1 n (mem_ball_zero_iff.mp hn.2)
  exact (congrArg Q ez).trans eq

theorem localLaw [CompactSpace M] (hol : AnalyticAt ℝ Q x.val) (zero : Q x.val = 0)
    (m : Mesh p h S k) (carry : Carries p h S A)
    (der : ∀ᶠ z in 𝓝 x.val, HasFDerivAt Q (A z) z) (span : RowSpan M A) (cut : Cut S x (A x)) :
    ∃ K r, LocalLaw R K Q r := by
  classical
  obtain ⟨G,back,center,decode⟩ := cut.inverse R hol zero der.self_of_nhds
  have all := a.full zero m carry der span back center decode hol
  let K (v : Five) : M := if h : G v ∈ M then ⟨G v,h⟩ else x
  have eq : G =ᶠ[𝓝 0] point K :=
    all.mono fun v hv => by simp only [point,K,dite_eq_left hv.1]
  have land : Landing x K Q := by
    refine ⟨Subtype.ext (eq.self_of_nhds.symm.trans center),back.congr eq,hol,?_,?_⟩
    · filter_upwards [eq,all] with v e h
      exact (congrArg Q e.symm).trans h.2
    have t := hol.continuousAt.tendsto.comp (continuous_subtype_val.tendsto x)
    rw [zero] at t
    filter_upwards [decode,t.eventually eq] with y hy ey
    exact Subtype.ext (ey.symm.trans hy)
  have c := land.cont.tendsto
  rw [land.start] at c
  have t := (c.comp (continuous_fst.tendsto ((0:Five),(0:Five)))).prodMk_nhds
    (c.comp (continuous_snd.tendsto (0,0)))
  have add := (R.joint.tendsto (x,x)).comp t
  simp only [Function.uncurry_apply_pair,R.zero] at add
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp ((t.eventually a).and
    ((add.eventually land.right).and ((continuous_fst.tendsto (0,0)).eventually land.left |>.and
      ((continuous_snd.tendsto (0,0)).eventually land.left))))
  refine ⟨K,r,land,hr,?_⟩
  intro u hu v hv
  obtain ⟨sum,right,left,other⟩ := ok (show (u,v) ∈ ball ((0:Five),0) r from
    mem_ball.mpr (max_lt (mem_ball.mp hu) (mem_ball.mp hv)))
  have e : readAt Q (R.add (K u) (K v)) = readAt Q (K u) + readAt Q (K v) := sum
  rw [show readAt Q (K u) = u from left,show readAt Q (K v) = v from other] at e
  exact right.symm.trans (congrArg K e)

end LocalSum
end ThreeBody.ReturnRows
