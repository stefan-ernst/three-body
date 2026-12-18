module

public import ThreeBody.ReturnDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Only require short paths based at launch. Propagate
equicontinuity before asking for any group structure. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Series Metric

variable {M : Set Z} [CompactSpace M] {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M} {L : ℝ}
  (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))

include minimal

theorem Series.from_point (c : Continuous S) (h : ContinuousAt (history S) x) :
    Nonempty (Rotation S x) := by
  apply States.of_continuous_history c minimal
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [Metric.continuousAt_iff']
  intro ε he
  have near := h.eventually (ball_mem_nhds _ (by positivity : 0 < ε/4))
  obtain ⟨i,hi⟩ := (minimal y).mem_nhds (eventually_eventually_nhds.mpr near)
  have first : ∀ᶠ z in 𝓝 y, ∀ j ∈ Finset.range i, dist (S^[j] z) (S^[j] y) < ε/2 :=
    (eventually_all_finset _).mpr fun j _ =>
      ((c.iterate j).tendsto y).eventually (ball_mem_nhds _ (half_pos he))
  filter_upwards [first,((c.iterate i).tendsto y).eventually hi] with z hz ht
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro j
  rcases lt_or_ge j i with lt|ge
  · exact (hz j (Finset.mem_range.mpr lt)).le
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ge
  change dist (S^[i+l] z) (S^[i+l] y) ≤ _
  rw [add_comm i,Function.iterate_add_apply,Function.iterate_add_apply]
  apply (BoundedContinuousFunction.dist_coe_le_dist (f := history S (S^[i] z))
    (g := history S (S^[i] y)) l).trans
  apply (dist_triangle_right _ _ (history S x)).trans
  linarith [mem_ball.mp ht,mem_ball.mp hi.self_of_nhds]

theorem Frame.rotation (a : Frame p h S x P B G V) (m : Mesh p h S k)
    (links : Links x L) (hl : 1 ≤ L) : Nonempty (Rotation S x) := by
  obtain ⟨D,hd,near⟩ := a.velocity m minimal
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  have hp := zero_lt_one.trans_le hl
  apply Series.from_point minimal m.cont
  rw [Metric.continuousAt_iff']
  intro ε he
  filter_upwards [links,ball_mem_nhds x (div_pos hr hp),
    ball_mem_nhds x (div_pos (half_pos he) (mul_pos hd hp))] with y path close small
  obtain ⟨γ,w,left,right,der⟩ := path
  have stay (t) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball x r := by
    have le := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => (γ s).val) (f' := w) (fun s hs => (der s hs).1)
      (fun s hs => (der s (Ico_subset_Icc_self hs)).2) t ht
    rw [left,sub_zero,← dist_eq_norm] at le
    exact le.trans_lt ((mul_le_of_le_one_right (by positivity) ht.2).trans_lt
      ((lt_div_iff₀' hp).mp (mem_ball.mp close)))
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro j
  let v (t : ℝ) := fderiv ℝ (samples p h j) (γ t) (w t)
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => (S^[j] (γ s)).val) (v t) (Icc 0 1) t := by
    simpa only [Function.comp_def,m.along] using!
      (m.hol j (γ t)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t (der t ht).1
  have bd (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖v t‖ ≤ ε/2 := by
    have mem := Ico_subset_Icc_self ht
    apply (sub (stay t mem) j (w t) ⟨γ,t,mem,rfl,(der t mem).1⟩).trans
    apply (mul_le_mul_of_nonneg_left (der t mem).2 hd.le).trans
    rw [← mul_assoc]
    exact ((lt_div_iff₀' (mul_pos hd hp)).mp (mem_ball.mp small)).le
  have le := norm_image_sub_le_of_norm_deriv_le_segment_01' d bd
  rw [left,right,← dist_eq_norm] at le
  exact le

end ThreeBody.ReturnRows
