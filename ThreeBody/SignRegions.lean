module

public import ThreeBody.SignCritical
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Count distinct Boolean patterns of weak polynomial inequalities.
The compact extremum argument only uses one point per pattern; the
sets on which the signs agree need not be connected. -/
@[expose] public noncomputable section
namespace ThreeBody.SignCount
open MvPolynomial Filter Set
open scoped Topology

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

def barrier (p : β → MvPolynomial ι ℝ) (B : ℝ) :=
  (C B - powers 2) * (∏ j, p j)^2

theorem barrier_degree (p : β → MvPolynomial ι ℝ) (B : ℝ) :
    (barrier p B).totalDegree ≤ 2 + 2 * ∑ j, (p j).totalDegree := by
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add
  · apply (totalDegree_sub ..).trans
    refine max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_)
    exact (totalDegree_pow ..).trans (by simp)
  · exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (totalDegree_finsetProd ..))

private theorem inside {B : ℝ} {z : ι → ℝ}
    (h : eval z (powers 2) < B) : ‖z‖ < B+2 := by
  simp only [powers,map_sum,map_pow,eval_X] at h
  have nn : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply lt_of_le_of_lt (b := B+1) _ (by linarith)
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B+1)).mpr
  intro i
  have le := Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z i+1/2)],by nlinarith [sq_nonneg (z i-1/2)]⟩

private theorem interior_peak (p : β → MvPolynomial ι ℝ) (w : ι → ℝ)
    (nz : ∀ j, eval w (p j) ≠ 0) {B A : ℝ} (pos : 0 < A)
    (room : eval w (powers 2) < B) (s : ℕ)
    (high : eval w (powers (2*s)) < A * eval w (barrier p B)) :
    ∃ z, IsLocalMax (fun x => eval x (C A * barrier p B - powers (2*s))) z ∧
      ∀ j, 0 < eval z (p j) * eval w (p j) := by
  let walls := ⋂ j, {x | 0 ≤ eval x (p j) * eval w (p j)}
  let K := Metric.closedBall (0 : ι → ℝ) (B+2) ∩ walls
  have compact : IsCompact K := (isCompact_closedBall ..).inter_right (isClosed_iInter fun j =>
    isClosed_le continuous_const ((continuous_eval (p j)).mul continuous_const))
  have hw : w ∈ K := by
    refine ⟨?_,mem_iInter.mpr fun j => mul_self_nonneg (eval w (p j))⟩
    simpa [Metric.mem_closedBall] using (inside room).le
  let F := C A * barrier p B - powers (2*s)
  obtain ⟨z,hz,best⟩ := compact.exists_isMaxOn ⟨w,hw⟩ (continuous_eval F).continuousOn
  have above : 0 < eval z F := lt_of_lt_of_le (by
    dsimp only [F]
    rw [map_sub,map_mul,eval_C]
    exact sub_pos.mpr high) (best hw)
  have nonneg : 0 ≤ eval z (powers (2*s)) := by
    simp only [powers,map_sum,map_pow,eval_X]
    apply Finset.sum_nonneg
    intro i _
    rw [mul_comm 2 s,pow_mul]
    exact sq_nonneg _
  unfold F at above
  rw [map_sub,map_mul,eval_C,sub_pos] at above
  have good := pos_of_mul_pos_right (nonneg.trans_lt above) pos.le
  rw [barrier,map_mul,map_sub,eval_C,map_pow,map_prod] at good
  have inner := inside (sub_pos.mp (pos_of_mul_pos_left good (sq_nonneg _)))
  have strict (j : β) : 0 < eval z (p j) * eval w (p j) := by
    apply lt_of_le_of_ne (mem_iInter.mp hz.2 j)
    have ne : eval z (p j) ≠ 0 := by
      intro e
      rw [Finset.prod_eq_zero (Finset.mem_univ j) e] at good
      simp at good
    exact Ne.symm (mul_ne_zero ne (nz j))
  refine ⟨z,best.isLocalMax ?_,strict⟩
  have near : ∀ᶠ x in 𝓝 z, ∀ j, 0 < eval x (p j) * eval w (p j) :=
    eventually_all.mpr fun j =>
      ((continuous_eval (p j)).mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (strict j))
  have ball : ∀ᶠ x in 𝓝 z, ‖x‖ < B+2 := continuous_norm.continuousAt.eventually (gt_mem_nhds inner)
  filter_upwards [ball,near] with x hx nx
  exact ⟨by simpa [Metric.mem_closedBall] using hx.le,mem_iInter.mpr fun j => (nx j).le⟩

theorem strict_bound (p : β → MvPolynomial ι ℝ) (x : α → ι → ℝ)
    (nz : ∀ a j, eval (x a) (p j) ≠ 0)
    (sep : ∀ a b, (∀ j, 0 < eval (x a) (p j) ↔ 0 < eval (x b) (p j)) → a = b) :
    Fintype.card α ≤ (3 + 2 * ∑ j, (p j).totalDegree) ^ Fintype.card ι := by
  obtain ⟨B,room⟩ := (eventually_all.mpr fun a =>
    eventually_gt_atTop (eval (x a) (powers 2))).exists
  let S := ∑ j, (p j).totalDegree
  let s := S+2
  have pos (a) : 0 < eval (x a) (barrier p B) := by
    rw [barrier,map_mul,map_sub,eval_C,map_pow,map_prod]
    exact mul_pos (sub_pos.mpr (room a)) (sq_pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ => nz a j))
  obtain ⟨A,ha,large⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun a =>
    eventually_gt_atTop (eval (x a) (powers (2*s)) / eval (x a) (barrier p B)))).exists
  choose z peak h using fun a =>
    interior_peak p (x a) (nz a) ha (room a) s ((div_lt_iff₀ (pos a)).mp (large a))
  have inj : Function.Injective z := by
    intro a b eq
    apply sep
    intro j
    have u := h a j
    rw [eq] at u
    have t := h b j
    rcases mul_pos_iff.mp u with u|u <;> rcases mul_pos_iff.mp t with t|t <;>
      constructor <;> intro <;> linarith
  apply peaks (p := C A * barrier p B) _ z inj
  · rw [show 3 + 2 * (∑ j, (p j).totalDegree) + 1 = 2*s by unfold s S; omega]
    exact peak
  · apply (totalDegree_mul ..).trans_lt
    rw [totalDegree_C,zero_add]
    exact (barrier_degree p B).trans_lt (by omega)

/-- Count Boolean tests with equality assigned to true. Shift by a
single sufficiently small positive value at the given representatives.
No nonzero-polynomial or generic-position hypothesis. -/
theorem weak_bound (p : β → MvPolynomial ι ℝ) (x : α → ι → ℝ)
    (sep : ∀ a b, (∀ j, 0 ≤ eval (x a) (p j) ↔ 0 ≤ eval (x b) (p j)) → a = b) :
    Fintype.card α ≤ (3 + 2 * ∑ j, (p j).totalDegree) ^ Fintype.card ι := by
  have shifts : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a j,
      (0 < eval (x a) (p j) + ε ↔ 0 ≤ eval (x a) (p j)) ∧
      eval (x a) (p j) + ε ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun j => ?_
    rcases lt_or_ge (eval (x a) (p j)) 0 with neg | nn
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr neg))] with ε h
      change ε < -eval (x a) (p j) at h
      exact ⟨⟨by intro; linarith,by intro; linarith⟩,by linarith⟩
    · filter_upwards [self_mem_nhdsWithin] with ε h
      have pos := add_pos_of_nonneg_of_pos nn (show 0 < ε from h)
      exact ⟨iff_of_true pos nn,pos.ne'⟩
  obtain ⟨ε,h⟩ := shifts.exists
  let q := fun j => p j + C ε
  apply le_trans (strict_bound q x (fun a j => by simpa [q] using (h a j).2) ?_)
  · apply Nat.pow_le_pow_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum fun j _ => (totalDegree_add ..).trans (by simp)
  · intro a b same
    apply sep a b
    intro j
    rw [← (h a j).1,← (h b j).1]
    simpa [q] using same j

end ThreeBody.SignCount
