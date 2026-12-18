module

public import ThreeBody.ReturnCluster
import Mathlib.Topology.Separation.CompletelyRegular

/-! TB-98. Two connectedness arguments. The derivative of each
return is constant, then the linear part of every nearby group
translation is the identity. The group law is only continuous. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc ReturnGroup Filter Topology Metric Set

private theorem constant {E : Type} [MetricSpace E] {r : ℝ} {f : Five → E}
    (hr : 0 < r) (c : ContinuousOn f (ball 0 r)) {D : Set E} (count : D.Countable)
    (mem : ∀ u ∈ ball 0 r, f u ∈ D) {u : Five} (hu : u ∈ ball 0 r) : f u = f 0 := by
  have image := (convex_ball (0:Five) r).isPreconnected.image f c
  exact count.isTotallyDisconnected _ (image_subset_iff.mpr mem) image
    ⟨u,hu,rfl⟩ ⟨0,mem_ball_self hr,rfl⟩

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x y : M} {K : Five → M} {Q : Z → Five} {C : Set Matrix5}
  {R : Rotation S x} {V : Set M} {r : ℝ}

structure Site (S : M → M) (x : M) (K : Five → M) (Q : Z → Five) (C : Set Matrix5)
    (y : M) : Prop where
  fiber : Fiber S x (jet S K Q) C y
  read : AnalyticAt ℝ Q y.val
  inv : ∀ᶠ z in 𝓝 y, K (readAt Q z) = z

structure Block (R : Rotation S x) (K : Five → M) (Q : Z → Five) (C : Set Matrix5)
    (V : Set M) (r : ℝ) : Prop where
  chart : Landing x K Q
  count : C.Countable
  near : V ∈ 𝓝 x
  pos : 0 < r
  source : ∀ u ∈ ball 0 r, AnalyticAt ℝ (point K) u ∧ readAt Q (K u) = u ∧
    V ∈ 𝓝 (K u) ∧ Site S x K Q C (K u)
  target : ∀ y ∈ V, ∀ u ∈ ball 0 r, Site S x K Q C (R.add y (K u))

theorem Landing.block (l : Landing x K Q) (R : Rotation S x) (spec : Spectrum S x K Q) :
    ∃ C V r, Block R K Q C V r := by
  obtain ⟨C,count,lim⟩ := spec
  have sites : ∀ᶠ y in 𝓝 x, Site S x K Q C y := by
    filter_upwards [lim,(continuous_subtype_val.tendsto x).eventually l.read.eventually_analyticAt,
      eventually_eventually_nhds.mpr l.right] with y a b c
    exact ⟨a,b,c⟩
  have c : Tendsto K (𝓝 0) (𝓝 x) := by rw [← l.start]; exact l.cont
  have add : Tendsto (fun z : M × Five => R.add z.1 (K z.2)) (𝓝 (x,0)) (𝓝 x) := by
    have t := (R.joint.tendsto (x,x)).comp
      ((continuous_fst.tendsto (x,(0:Five))).prodMk_nhds (c.comp (continuous_snd.tendsto (x,0))))
    simpa only [Function.uncurry_apply_pair,R.zero] using! t
  obtain ⟨V,hv,U,hu,sub⟩ := mem_nhds_prod_iff.mp (add.eventually sites)
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
    (l.hol.eventually_analyticAt.and (l.left.and (c.eventually ((eventually_eventually_nhds.mpr hv).and sites)))))
  exact ⟨C,V,r,l,count,hv,hr,fun _ h => (ok h).2,
    fun _ h _ u => sub (show (_,_) ∈ V ×ˢ U from ⟨h,(ok u).1⟩)⟩

namespace Block
variable (b : Block R K Q C V r)
include b

theorem affine (m : Mesh p h S k) (j : ℕ) (hj : S^[j] x ∈ V) :
    EqOn (actionAt S K Q j) (fun u => readAt Q (S^[j] x) + jet S K Q j u) (ball 0 r) := by
  have target (u) (hu : u ∈ ball 0 r) : Site S x K Q C (S^[j] (K u)) := by
    rw [← R.shift]
    exact b.target _ hj _ hu
  have hol (u) (hu : u ∈ ball 0 r) : AnalyticAt ℝ (actionAt S K Q j) u :=
    Landing.analytic m j (b.source u hu).1 (target u hu).read
  have mem (u) (hu : u ∈ ball 0 r) : fderiv ℝ (actionAt S K Q j) u ∈ ratios C := by
    obtain ⟨_,left,_,src⟩ := b.source u hu
    exact b.chart.ratio m j left src.fiber (target u hu).fiber src.read src.inv (hol u hu)
  have linear := fun u => (jet S K Q j).hasFDerivAt (x := u) |>.const_add (readAt Q (S^[j] x))
  refine isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (convex_ball _ _).isPreconnected
    (fun u hu => (hol u hu).differentiableAt.differentiableWithinAt)
    (fun u _ => (linear u).differentiableAt.differentiableWithinAt) ?_ (mem_ball_self b.pos) ?_
  · intro u hu
    rw [(linear u).fderiv]
    exact constant b.pos (fun z hz => (hol z hz).fderiv.continuousAt.continuousWithinAt)
      (countable_ratios b.count) mem hu
  · simp [actionAt,b.chart.start]

private theorem displacement (m : Mesh p h S k) {u : Five} (hu : u ∈ ball 0 r)
    {v : Five} (hv : v ∈ ball 0 r) :
    readAt Q (R.add (K v) (K u)) - readAt Q (K v) ∈ (fun A : Matrix5 => A u) '' C := by
  have site := (b.source v hv).2.2.2
  obtain ⟨A,limit,_⟩ := site.fiber.2
  refine ⟨A,site.fiber.1 _ limit,?_⟩
  obtain ⟨n,_,arrive,mat⟩ := limit
  have inside : ∀ᶠ i in atTop, S^[n i] x ∈ V :=
    arrive.eventually (b.source v hv).2.2.1
  have read := fun (y : M) (s : Site S x K Q C y) =>
    s.read.continuousAt.tendsto.comp (continuous_subtype_val.tendsto y)
  have add := (R.joint.tendsto (K v,K u)).comp (arrive.prodMk_nhds tendsto_const_nhds)
  have diff := ((read _ (b.target _ (mem_of_mem_nhds (b.source v hv).2.2.1) u hu)).comp add).sub
    ((read _ site).comp arrive)
  have ev := ((ContinuousLinearMap.apply ℝ Five u).continuous.tendsto A).comp mat
  refine tendsto_nhds_unique_of_eventuallyEq ev diff ?_
  filter_upwards [inside] with i hi
  change jet S K Q (n i) u = readAt Q (R.add (S^[n i] x) (K u)) - readAt Q (S^[n i] x)
  rw [R.shift,← actionAt,b.affine m _ hi hu,add_sub_cancel_left]

theorem add (m : Mesh p h S k) {u v : Five} (hv : v ∈ ball 0 r) (hu : u ∈ ball 0 r) :
    R.add (K v) (K u) = K (v+u) := by
  let f (w : Five) := readAt Q (R.add (K w) (K u)) - readAt Q (K w)
  have cont : ContinuousOn f (ball 0 r) := by
    intro w hw
    obtain ⟨hol,_,near,site⟩ := b.source w hw
    have c : ContinuousAt K w := tendsto_subtype_rng.mpr hol.continuousAt
    have add : ContinuousAt (fun z => R.add (K z) (K u)) w :=
      R.joint.continuousAt.comp (f := fun z => (K z,K u)) (c.prodMk_nhds continuousAt_const)
    have read (y : M) (s : Site S x K Q C y) : ContinuousAt (readAt Q : M → Five) y :=
      s.read.continuousAt.comp continuous_subtype_val.continuousAt
    exact (((read _ (b.target _ (mem_of_mem_nhds near) u hu)).comp
      (f := fun z => R.add (K z) (K u)) add).sub
      ((read _ site).comp c)).continuousWithinAt
  have same := constant b.pos cont (b.count.image (fun A : Matrix5 => A u))
    (fun _ hw => b.displacement m hu hw) hv
  simp only [f,b.chart.start,b.chart.zero,R.zero,(b.source u hu).2.1,(b.source v hv).2.1,
    sub_zero] at same
  have val := (b.target _ (mem_of_mem_nhds (b.source v hv).2.2.1) u hu).inv.self_of_nhds
  exact val.symm.trans (congrArg K ((sub_eq_iff_eq_add.mp same).trans (add_comm ..)))

end Block

theorem Landing.local_add (l : Landing x K Q) (m : Mesh p h S k) (R : Rotation S x)
    (spec : Spectrum S x K Q) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ ball 0 r, ∀ v ∈ ball 0 r, R.add (K u) (K v) = K (u+v) := by
  obtain ⟨_,_,r,b⟩ := l.block R spec
  exact ⟨r,b.pos,fun _ hu _ hv => b.add m hu hv⟩

end ThreeBody.ReturnRows
