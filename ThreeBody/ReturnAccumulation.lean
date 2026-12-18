module

public import ThreeBody.ReturnShifts
import Mathlib.Tactic.Linarith

/-! TB-98. Every center can approach a visited point, even when
initially only forward density is known. This rules out rank loss
at unvisited limits without assuming an inverse action. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Filter Metric Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G : M → Slide → Z} {x y : M}

def Late (S : M → M) (x y : M) : Prop :=
  ∀ N : ℕ, ∀ V ∈ 𝓝 y, ∃ i ≥ N, S^[i] x ∈ V

private theorem late_of_missed (dense : DenseRange (fun i : ℕ => S^[i] x))
    (miss : ∀ i : ℕ, S^[i] x ≠ y) : Late S x y := by
  intro N V hv
  let past := (fun i : ℕ => S^[i] x) '' Iio N
  have away : pastᶜ ∈ 𝓝 y := by
    apply ((finite_Iio N).image (fun i : ℕ => S^[i] x)).isClosed.compl_mem_nhds
    rintro ⟨i,_,hi⟩
    exact miss i hi
  obtain ⟨i,hi,out⟩ := dense.mem_nhds (inter_mem hv away)
  exact ⟨i,le_of_not_gt fun lt => out ⟨i,lt,rfl⟩,hi⟩

namespace Pattern
variable [CompactSpace M] (t : Pattern p h S k G)
include t

private theorem arrive (safe : Cell.Safe p h (2^k+1)) (late : Late S x y)
    {z : M} (visits : Late S x z) : Late S y z := by
  intro N V hv
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨i,_,close⟩ := late 0 _ (t.stable safe y (half_pos he))
  obtain ⟨j,hj,near⟩ := visits (N+i) _ (ball_mem_nhds z (half_pos he))
  refine ⟨j-i,by omega,sub (mem_ball.mpr ?_)⟩
  have hi := close (j-i)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ j),dist_comm] at hi
  exact (dist_triangle _ (S^[j] x) _).trans_lt (by linarith [mem_ball.mp near])

private theorem nearby_returns (safe : Cell.Safe p h (2^k+1)) (back : Late S y y) :
    ∀ᶠ z in 𝓝 y, Late S z z := by
  obtain ⟨H,r,b⟩ := t.shifts safe zero_lt_one
  filter_upwards [t.overlap y _
    (inter_mem (ball_mem_nhds 0 (half_pos b.pos)) (b.same y))] with z hz
  obtain ⟨a,⟨ha,eq⟩,same⟩ := hz
  have atZero : H y a = z.val := eq.trans (by simpa [t.center] using same.eq_of_nhds.symm)
  have follow := b.follow y z a (ball_subset_ball (half_le_self b.pos.le) ha) atZero
  intro N V hv
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
  have cont := (b.continuous t.overlap ha).tendsto y
  obtain ⟨n,hn,near⟩ := back N _ (cont.eventually (ball_mem_nhds _ he))
  refine ⟨n,hn,sub (mem_ball.mpr ?_)⟩
  rw [Subtype.dist_eq,← follow,← atZero]
  exact mem_ball.mp near

theorem approaches (safe : Cell.Safe p h (2^k+1))
    (dense : DenseRange (fun i : ℕ => S^[i] x)) (y : M) :
    ∃ i : ℕ, S^[i] x ∈ closure (range (fun j : ℕ => S^[j] y)) := by
  by_cases hit : ∃ i : ℕ, S^[i] x = y
  · obtain ⟨i,hi⟩ := hit
    exact ⟨i,subset_closure ⟨0,hi.symm⟩⟩
  have late := late_of_missed dense (not_exists.mp hit)
  obtain ⟨i,ret⟩ := dense.mem_nhds (t.nearby_returns safe (t.arrive safe late late))
  have visits : Late S x (S^[i] x) := by
    intro N V hv
    obtain ⟨j,hj,mem⟩ := ret N V hv
    exact ⟨j+i,by omega,by rwa [Function.iterate_add_apply]⟩
  refine ⟨i,_root_.mem_closure_iff.mpr ?_⟩
  intro V ho hv
  obtain ⟨j,_,mem⟩ := t.arrive safe late visits 0 V (ho.mem_nhds hv)
  exact ⟨S^[j] y,mem,j,rfl⟩

end Pattern
end ThreeBody.ReturnRows
