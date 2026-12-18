module

public import ThreeBody.ReturnVisits
public import ThreeBody.PredictionPhase
import Mathlib.Tactic.Linarith

/-! TB-98. In the real-sheet criterion every center visits each
launch neighborhood. For a fixed window the waiting time is bounded. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Pattern
open PredictionTarget BlockArc BlockLearn Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x y : M} {G : M → Slide → Z} (t : Pattern p h S k G)
  (safe : Cell.Safe p h (2^k+1))
  (dense : DenseRange (fun i : ℕ => S^[i] x))

include t safe

theorem mesh : Mesh p h S k := ⟨safe,t.inside,t.regular,t.step⟩

private theorem previous (back : Late S (S y) (S y)) : Late S y y := by
  have m := t.mesh safe
  have c := (analyticStep (opposite safe) (m.small (S y)).le).continuousAt.tendsto
  rw [m.back] at c
  intro N V hv
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
  have close := (c.comp (continuous_subtype_val.tendsto (S y))).eventually (ball_mem_nhds _ he)
  obtain ⟨i,hi,mem⟩ := back N _ close
  refine ⟨i,hi,sub (mem_ball.mpr ?_)⟩
  change realStep p (-h) (S^[i] (S y)).val ∈ ball y.val ε at mem
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',m.back] at mem
  exact mem_ball.mp mem

variable [CompactSpace M]
include dense

theorem recurrent : Late S x x := by
  obtain ⟨z,f,mono,lim⟩ := SeqCompactSpace.tendsto_subseq (fun i : ℕ => S^[i] x)
  have late : Late S x z := by
    intro N V hv
    obtain ⟨i,hi,mem⟩ := ((mono.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (lim.eventually hv)).exists
    exact ⟨f i,hi,mem⟩
  obtain ⟨i,ret⟩ := dense.mem_nhds (t.nearby_returns safe (t.arrive safe late late))
  induction i with
  | zero => exact ret
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at ret
    exact ih (t.previous safe ret)

theorem minimal (y z : M) : Late S y z := by
  have late (u : M) : Late S x u := by
    intro N V hv
    obtain ⟨i,hi⟩ := dense.mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hv))
    have c := ((t.mesh safe).cont.iterate i).tendsto x
    obtain ⟨j,hj,mem⟩ := t.recurrent safe dense N _
      (c.eventually (isOpen_interior.mem_nhds hi))
    exact ⟨i+j,by omega,by rw [Function.iterate_add_apply]; exact interior_subset mem⟩
  exact t.arrive safe (late y) (late z)

theorem wait {U : Set M} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ N : ℕ, ∀ y, ∃ i ≤ N, S^[i] y ∈ U := by
  let V (i : ℕ) := S^[i] ⁻¹' U
  have cover : univ ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨i,_,hi⟩ := t.minimal safe dense y x 0 U (ho.mem_nhds hx)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨I,sub⟩ := isCompact_univ.elim_finite_subcover V
    (fun i => ho.preimage ((t.mesh safe).cont.iterate i)) cover
  refine ⟨I.sup id,fun y => ?_⟩
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub (mem_univ y))
  exact ⟨i,Finset.le_sup (f := id) hi,mem⟩

omit safe dense [CompactSpace M] in
theorem iterated (y : M) (i : ℕ) :
    (realStep p h)^[i] ∘ G y =ᶠ[𝓝 0] G (S^[i] y) := by
  induction i with
  | zero => exact .rfl
  | succ i ih =>
    rw [Function.iterate_succ',Function.comp_assoc,Function.iterate_succ_apply']
    refine (ih.fun_comp _).trans ?_
    filter_upwards [t.graph (S^[i] y),t.move (S^[i] y)] with u fix step
    rwa [Function.comp_apply,graphStep,Function.comp_apply,fix] at step

theorem localOffsets (rank : Function.Injective (fderiv ℝ (G x) 0)) :
    ∃ U N a, Window p h S x U N (G x) a ∧ ∀ y ∈ U, G y =ᶠ[𝓝 0] atOffset (G x) a y := by
  obtain ⟨q,hq,left⟩ := immersion_readout (t.hol x) rank
  let a (y : M) := q y.val
  have zero : a x = 0 := by simpa [a,t.center] using left.self_of_nhds
  let good (y : M) := ContinuousAt a y ∧ G x (a y) = y.val ∧
    AnalyticAt ℝ (G x) (a y) ∧ (∀ᶠ u in 𝓝 (a y), liftState (G x u) = G x u) ∧
    G y =ᶠ[𝓝 0] atOffset (G x) a y
  have near : ∀ᶠ y in 𝓝 x, good y := by
    rw [t.center] at hq
    have c : Tendsto a (𝓝 x) (𝓝 0) := by
      rw [← zero]
      exact hq.continuousAt.tendsto.comp (continuous_subtype_val.tendsto x)
    filter_upwards [t.overlap x _ left,c.eventually (t.hol x).eventually_analyticAt,
      c.eventually (eventually_eventually_nhds.mpr (t.graph x)),
      (continuous_subtype_val.tendsto x).eventually hq.eventually_analyticAt] with y hy hol gr read
    obtain ⟨b,hb,same⟩ := hy
    have e : y.val = G x b := by simpa [t.center] using same.eq_of_nhds
    have eq : a y = b := (congrArg q e).trans hb
    refine ⟨read.continuousAt.comp continuous_subtype_val.continuousAt,by rw [eq,e],hol,gr,?_⟩
    unfold atOffset
    rw [eq]
    exact same
  let U := interior {y | good y}
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr near
  have info (y : M) (hy : y ∈ U) : good y := interior_subset hy
  obtain ⟨N,reach⟩ := t.wait safe dense isOpen_interior hx
  refine ⟨U,N,a,⟨isOpen_interior,hx,zero,reach,fun y hy => (info y hy).1,
    fun y hy => (info y hy).2.1,fun y hy => (info y hy).2.2.1,
    fun y hy => (info y hy).2.2.2.1,?_⟩,fun y hy => (info y hy).2.2.2.2⟩
  intro n j _ _ hy hz _
  exact ((info _ hy).2.2.2.2.symm.fun_comp _).trans
    ((t.iterated _ j).trans (info _ hz).2.2.2.2)

end ThreeBody.ReturnRows.Pattern
