module

public import ThreeBody.ReturnTelescope
import Mathlib.Tactic.Positivity

/-! TB-98. On a minimal carrier, local continuity in the norm of
forward histories propagates to every center. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set

variable {M : Set Z} [CompactSpace M] {S : M → M} {x : M} {P : Rows5} {F : Five → Record}

def history (S : M → M) (y : M) : Record :=
  BoundedContinuousFunction.mkOfDiscrete (fun n : ℕ => (S^[n] y).val) (diam (univ : Set M))
    (fun i j => dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ (S^[i] y)) (mem_univ (S^[j] y)))

theorem rewind (c : Continuous S) (y : M) (i : ℕ) (h : ContinuousAt (history S) (S^[i] y)) :
    ContinuousAt (history S) y := by
  rw [Metric.continuousAt_iff']
  intro ε he
  have tail := (h.tendsto.comp ((c.iterate i).tendsto y)).eventually
    (ball_mem_nhds _ (half_pos he))
  have first : ∀ᶠ z in 𝓝 y, ∀ j ∈ Finset.range i, dist (S^[j] z) (S^[j] y) < ε/2 :=
    (eventually_all_finset _).mpr fun j _ =>
      ((c.iterate j).tendsto y).eventually (ball_mem_nhds _ (half_pos he))
  filter_upwards [first,tail] with z hz ht
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro j
  rcases lt_or_ge j i with lt|ge
  · exact (hz j (Finset.mem_range.mpr lt)).le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  change dist (S^[i+k] z) (S^[i+k] y) ≤ _
  rw [add_comm i,Function.iterate_add_apply,Function.iterate_add_apply]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := history S (S^[i] z))
    (g := history S (S^[i] y)) k).trans (mem_ball.mp ht).le

namespace States
variable (a : States S x P F) (c : Continuous S)
  (minimal : ∀ y : M, DenseRange (fun i : ℕ => S^[i] y))
include a c

theorem extend (dense : DenseRange (fun i : ℕ => S^[i] x)) :
    ∀ᶠ y in 𝓝 x, history S y = F (obs P x y) := by
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  filter_upwards [eventually_eventually_nhds.mpr a.matchAt,
    t.eventually a.hol.eventually_analyticAt] with y matchY hol
  ext j : 1
  have ht := ((atTime j).continuous.continuousAt.comp
    (hol.continuousAt.comp ((obs_cont P x).continuousAt (x := y))))
  by_contra ne
  have neg := ((continuous_subtype_val.comp (c.iterate j)).continuousAt.sub ht).eventually_ne
    (sub_ne_zero.mpr ne)
  obtain ⟨i,hi,hne⟩ := dense.mem_nhds (matchY.and neg)
  exact hne (sub_eq_zero.mpr (hi i rfl j).symm)

include minimal

theorem continuous : Continuous (history S) := by
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨i,hi,hol⟩ := (minimal y).mem_nhds ((eventually_eventually_nhds.mpr
    (a.extend c (minimal x))).and (t.eventually a.hol.eventually_analyticAt))
  have eq : history S =ᶠ[𝓝 (S^[i] y)] F ∘ obs P x := hi
  exact rewind c y i ((hol.continuousAt.comp (obs_cont P x).continuousAt).congr eq.symm)

omit a in
theorem of_continuous_history (cont : Continuous (history S)) : Nonempty (Rotation S x) := by
  have onto : Function.Surjective S := by
    intro y
    apply (minimal (S x)).induction_on y (p := fun z => z ∈ range S)
      (isCompact_range c).isClosed
    intro j
    exact ⟨S^[j] x,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']⟩
  have uni := CompactSpace.uniformContinuous_of_continuous cont
  choose δ pos bound using fun n : ℕ => Metric.uniformContinuous_iff.mp uni
    (2/(n+1:ℝ)) (by positivity)
  let D := diam (univ : Set M)
  apply of_modulus onto c (minimal x) 0 (fun n => D / δ n)
  intro n _ j y z
  have hd : 0 ≤ D := diam_nonneg
  have hp := pos n
  rcases lt_or_ge (dist y z) (δ n) with small|large
  · exact ((BoundedContinuousFunction.dist_coe_le_dist (f := history S y) (g := history S z) j).trans
      (bound n small).le).trans (le_add_of_nonneg_left (by positivity))
  have le : D ≤ D / δ n * dist y z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left large hd
  exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
    (le.trans (le_add_of_nonneg_right (by positivity)))

theorem rotation : Nonempty (Rotation S x) :=
  of_continuous_history c minimal (a.continuous c minimal)

end States
end ThreeBody.ReturnRows.Series
