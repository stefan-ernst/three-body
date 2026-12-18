module

public import ThreeBody.ReturnEnclosure
public import ThreeBody.ReturnSingle

/-! TB-98. From a carrier-wide family to finitely many bounded-lag
formulas on one disk and back. No density test in the finite version. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn BlockCheck Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {G : M → Slide → Z}

private theorem branchAt {j : ℕ} {g : Slide → Z} {u v : Slide} {r : ℝ}
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r)
    (eq : ∀ᶠ z in 𝓝 (0:Slide), (realStep p h)^[j] (g (u+z)) = g (v+z)) :
    ∃ b : Branch, b.law p h g r j ∧ u ∈ b.domain := by
  have c : Tendsto (fun z => z-u) (𝓝 u) (𝓝 0) := by
    simpa using (show Continuous (fun z => z-u) by fun_prop).tendsto u
  have d : Tendsto (fun z => z+(v-u)) (𝓝 u) (𝓝 v) := by
    simpa using (show Continuous (fun z => z+(v-u)) by fun_prop).tendsto u
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp ((c.eventually eq).and
    ((isOpen_ball.eventually_mem hu).and (d.eventually (isOpen_ball.mem_nhds hv))))
  refine ⟨⟨u,δ,v-u⟩,?_,mem_ball_self hd⟩
  intro z hz
  obtain ⟨e,a,b⟩ := sub hz
  refine ⟨ball_subset_closedBall a,ball_subset_closedBall b,?_⟩
  rw [add_sub_cancel,show v+(z-u) = z+(v-u) by abel] at e
  exact e

theorem Pattern.branches [CompactSpace M] (t : Pattern p h S k G)
    (safe : Cell.Safe p h (2^k+1)) (dense : DenseRange (fun i : ℕ => S^[i] x))
    (rank : Function.Injective (fderiv ℝ (G x) 0)) :
    ∃ U N r, Branches p h S x U N (G x) r := by
  classical
  obtain ⟨U,_,a,w,eq⟩ := t.localOffsets safe dense rank
  obtain ⟨q,_,left⟩ := immersion_readout (t.hol x) rank
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (left.and ((t.hol x).eventually_analyticAt.and (t.graph x)))
  have inj : InjOn (G x) (closedBall 0 r) := by
    intro u hu v hv e
    exact (sub hu).1.symm.trans ((congrArg q e).trans (sub hv).1)
  have zero := (w.offset x w.start).tendsto
  rw [w.zero] at zero
  obtain ⟨δ,hd,near⟩ := nhds_basis_closedBall.mem_iff.mp
    ((w.opened.eventually_mem w.start).and (zero.eventually (ball_mem_nhds _ hr)))
  obtain ⟨N,reach⟩ := t.wait safe dense isOpen_ball (mem_ball_self hd)
  refine ⟨ball x δ,N,r,isOpen_ball,mem_ball_self hd,reach,hr,t.center x,
    fun _ hu => (sub hu).2.1,fun _ hu => (sub hu).2.2,inj,?_,?_⟩
  · intro y hy
    obtain ⟨mem,small⟩ := near (ball_subset_closedBall hy)
    exact ⟨a y,small,w.value _ mem⟩
  intro j _ _
  let K := closedBall x δ ∩ S^[j] ⁻¹' closedBall x δ
  have compact : IsCompact K := (isClosed_closedBall.inter
    (isClosed_closedBall.preimage ((t.mesh safe).cont.iterate j))).isCompact
  have image : IsCompact (a '' K) := compact.image_of_continuousOn
    fun y hy => (w.offset y (near hy.1).1).continuousWithinAt
  let B := {b : Branch | b.law p h (G x) r j}
  have cover : a '' K ⊆ ⋃ b ∈ B, b.domain := by
    rintro _ ⟨y,⟨hy,hz⟩,rfl⟩
    obtain ⟨u,hu⟩ := near hy
    obtain ⟨v,hv⟩ := near (show S^[j] y ∈ closedBall x δ from hz)
    have law := ((eq _ u).symm.fun_comp ((realStep p h)^[j])).trans
      ((t.iterated _ j).trans (eq _ v))
    obtain ⟨b,hb,mem⟩ := branchAt (p := p) (h := h) (j := j) (g := G x) hu hv law
    exact mem_iUnion₂.mpr ⟨b,hb,mem⟩
  obtain ⟨C,good,fin,all⟩ := image.elim_finite_subcover_image (fun _ _ => isOpen_ball) cover
  refine ⟨fin.toFinset,fun _ hb => good (fin.mem_toFinset.mp hb),?_⟩
  intro y hy hz u hu val
  have mem := near (ball_subset_closedBall hy)
  have same : u = a y := inj (ball_subset_closedBall hu) (ball_subset_closedBall mem.2)
    (val.trans (w.value _ mem.1).symm)
  obtain ⟨b,hb,inDom⟩ := mem_iUnion₂.mp (all ⟨y,
    ⟨ball_subset_closedBall hy,ball_subset_closedBall hz⟩,same.symm⟩)
  exact ⟨b,fin.mem_toFinset.mpr hb,inDom⟩

def FiniteRules (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ)
    (U : Set M) (N : ℕ) (g : Slide → Z) (r : ℝ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    Branches q.m (σ/2^d) S x U N g r ∧ Function.Injective (fderiv ℝ g 0) ∧
    moment q.m x.val 2 ≠ 0 ∧ Flat q.m (moment q.m x.val) g

theorem finite_iff {q : Query} {σ : ℚ} : FiniteRules q σ ↔ RealSheets q σ := by
  constructor
  · rintro ⟨M,c,S,x,d,k,U,N,g,r,start,hk,hn,m,b,rank,spin,flat⟩
    obtain ⟨a,w⟩ := b.window m
    obtain ⟨L,compact,T,z,V,f,e,dense,mesh,window⟩ := w.enclosure m
    apply single_iff.mp
    refine ⟨L,compact,T,z,d,k,V,N,g,f,e.trans start,hk,hn,dense,mesh,window,rank,?_⟩
    rw [e]; exact ⟨spin,flat⟩
  · rintro ⟨M,c,S,x,d,k,G,start,hk,hn,safe,dense,t,rank,spin,flat⟩
    obtain ⟨U,N,r,b⟩ := t.branches safe dense rank
    exact ⟨M,c,S,x,d,k,U,N,G x,r,start,hk,hn,t.mesh safe,b,rank,spin,flat⟩

theorem finite_predict : ReturnCell.Prediction FiniteRules := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (finite_iff.mp geom)

end ThreeBody.ReturnRows
