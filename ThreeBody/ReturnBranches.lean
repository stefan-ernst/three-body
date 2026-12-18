module

public import ThreeBody.ReturnVisits

/-! TB-98. A finite family of translations on open parameter balls.
Only bounded lags and a forward invariant enclosure are tested. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k N : ℕ}
  {x y : M} {g : Slide → Z} {r : ℝ} {U : Set M}

structure Branch where
  center : Slide
  radius : ℝ
  shift : Slide

def Branch.domain (b : Branch) := ball b.center b.radius

def Branch.law (p : Body → ℚ) (h : ℚ) (g : Slide → Z) (r : ℝ) (j : ℕ) (b : Branch) :=
  ∀ u ∈ b.domain, u ∈ closedBall 0 r ∧ u + b.shift ∈ closedBall 0 r ∧
    (realStep p h)^[j] (g u) = g (u + b.shift)

structure Branches (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (U : Set M) (N : ℕ)
    (g : Slide → Z) (r : ℝ) : Prop where
  opened : IsOpen U
  start : x ∈ U
  reach : ∀ y, ∃ i ≤ N, S^[i] y ∈ U
  pos : 0 < r
  zero : g 0 = x.val
  hol : AnalyticOnNhd ℝ g (closedBall 0 r)
  graph : ∀ u ∈ closedBall 0 r, liftState (g u) = g u
  inj : InjOn g (closedBall 0 r)
  image : ∀ y ∈ U, y.val ∈ g '' ball 0 r
  rules : ∀ j : ℕ, 0 < j → j ≤ N+1 → ∃ B : Finset Branch,
    (∀ b ∈ B, b.law p h g r j) ∧
    ∀ y ∈ U, S^[j] y ∈ U → ∀ u ∈ ball 0 r, g u = y.val → ∃ b ∈ B, u ∈ b.domain

namespace Branches
variable (b : Branches p h S x U N g r)
include b

private theorem offsets :
    ∃ a : M → Slide, ∀ y ∈ U, a y ∈ ball 0 r ∧ g (a y) = y.val ∧ ContinuousAt a y := by
  classical
  choose! a mem eq using b.image
  refine ⟨a,fun y hy => ⟨mem y hy,eq y hy,?_⟩⟩
  refine tendsto_def.mpr fun V hv => ?_
  let K := closedBall (0:Slide) r \ interior V
  have compact : IsCompact K := (isCompact_closedBall _ _).diff isOpen_interior
  have closed := (compact.image_of_continuousOn
    (b.hol.continuousOn.mono (show K ⊆ closedBall 0 r from sdiff_subset))).isClosed
  have miss : y.val ∉ g '' K := by
    rintro ⟨u,⟨hu,out⟩,e⟩
    have same := b.inj hu (ball_subset_closedBall (mem y hy)) (e.trans (eq y hy).symm)
    exact out (same ▸ mem_interior_iff_mem_nhds.mpr hv)
  filter_upwards [b.opened.eventually_mem hy,
    (continuous_subtype_val.tendsto y).eventually (closed.compl_mem_nhds miss)] with z hz out
  change a z ∈ V
  apply interior_subset
  by_contra bad
  exact out ⟨a z,⟨ball_subset_closedBall (mem z hz),bad⟩,eq z hz⟩

theorem window (m : Mesh p h S k) : ∃ a, Window p h S x U N g a := by
  obtain ⟨a,loc⟩ := b.offsets
  have orbit (y : M) (j : ℕ) : (realStep p h)^[j] y.val = (S^[j] y).val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,m.step,Function.iterate_succ_apply']
  refine ⟨a,b.opened,b.start,b.inj (ball_subset_closedBall (loc x b.start).1)
    (mem_closedBall_self b.pos.le) ((loc x b.start).2.1.trans b.zero.symm),
    b.reach,fun y hy => (loc y hy).2.2,fun y hy => (loc y hy).2.1,
    fun y hy => b.hol _ (ball_subset_closedBall (loc y hy).1),?_,?_⟩
  · intro y hy
    exact (isOpen_ball.eventually_mem (loc y hy).1).mono
      fun u hu => b.graph u (ball_subset_closedBall hu)
  intro n j hj bd hy hz _
  obtain ⟨B,law,cover⟩ := b.rules j hj bd
  let y := S^[n] x
  obtain ⟨c,hc,inDom⟩ := cover y hy hz _ (loc y hy).1 (loc y hy).2.1
  have atY := law c hc _ inDom
  have eq : a (S^[j] y) = a y + c.shift := by
    apply b.inj (ball_subset_closedBall (loc _ hz).1) atY.2.1
    rw [← atY.2.2,(loc y hy).2.1,orbit,(loc _ hz).2.1]
  have small : Tendsto (fun u => a y + u) (𝓝 0) (𝓝 (a y)) := by
    simpa using (show Continuous (fun u => a y + u) by fun_prop).tendsto 0
  filter_upwards [small.eventually (isOpen_ball.mem_nhds inDom)] with u hu
  change (realStep p h)^[j] (g (a y + u)) = g (a (S^[j] y) + u)
  rw [(law c hc _ hu).2.2,eq,add_right_comm]

end Branches
end ThreeBody.ReturnRows
