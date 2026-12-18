module

public import ThreeBody.PredictionStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Bounded samples of the exact series give one real solution
including the endpoints. No path or flow identity is input to the TM. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Set Filter Topology

private theorem paste {f : Z → Z} {w v : ℝ → Z} {t : ℝ} (ht : 0 ≤ t)
    (same : w t = v 0)
    (dw : ∀ s ∈ Icc 0 t, HasDerivAt w (f (w s)) s)
    (dv : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt v (f (v s)) s) :
    ∃ u : ℝ → Z, EqOn u w (Iic t) ∧ u (t+1) = v 1 ∧
      ∀ s ∈ Icc 0 (t+1), HasDerivAt u (f (u s)) s := by
  let b := fun s => v (s-t)
  let u := fun s => if s ≤ t then w s else b s
  have left : EqOn u w (Iic t) := fun _ hs => ite_eq_left hs
  have right : EqOn u b (Ici t) := by
    intro s hs
    rcases (show t ≤ s from hs).eq_or_lt with rfl|lt
    · simp [u,b,same]
    · exact ite_eq_right lt.not_ge
  have db (s) (hs : s ∈ Icc t (t+1)) : HasDerivAt b (f (b s)) s := by
    have h := dv (s-t) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa [b] using! h.scomp s ((hasDerivAt_id' s).sub_const t)
  refine ⟨u,left,by rw [right (by simp : t+1 ∈ Ici t)]; simp [b],?_⟩
  intro s hs
  rcases lt_trichotomy s t with lt|rfl|gt
  · rw [left lt.le]
    exact (dw s ⟨hs.1,lt.le⟩).congr_of_eventuallyEq
      (left.eventuallyEq_of_mem (Iic_mem_nhds lt))
  · have l : HasDerivWithinAt u (f (u s)) (Iic s) s := by
      rw [left (show s ∈ Iic s from le_rfl)]
      exact (dw s (right_mem_Icc.mpr ht)).hasDerivWithinAt.congr_of_mem
        (fun _ h => left h) le_rfl
    have r : HasDerivWithinAt u (f (u s)) (Ici s) s := by
      rw [right (show s ∈ Ici s from le_rfl)]
      exact (db s ⟨le_rfl,by linarith⟩).hasDerivWithinAt.congr_of_mem
        (fun _ h => right h) le_rfl
    exact (l.union r).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [right gt.le]
    exact (db s ⟨gt.le,hs.2⟩).congr_of_eventuallyEq
      (right.eventuallyEq_of_mem (Ici_mem_nhds gt))

variable {m : Body → ℚ} {h : ℚ} {R : ℝ}

theorem path_of_iterates (safe : Cell.Safe m h R) {x : Z} {N : ℕ}
    (bd : ∀ i ≤ N, ‖(realStep m h)^[i] x‖+1 ≤ R) :
    ∃ w : ℝ → Z, (∀ i : ℕ, i ≤ N → w i = (realStep m h)^[i] x) ∧
      ∀ s ∈ Icc (0:ℝ) N, HasDerivAt w (vector m h (w s)) s := by
  induction N with
  | zero =>
    obtain ⟨w,init,_,dw⟩ := step_arc safe (bd 0 le_rfl)
    refine ⟨w,?_,fun s hs => (dw s ⟨hs.1,hs.2.trans (by simp)⟩).2⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa using init
  | succ N ih =>
    obtain ⟨w,sw,dw⟩ := ih (fun i hi => bd i (by omega))
    obtain ⟨v,init,stop,dv⟩ := step_arc safe (bd N (by omega))
    obtain ⟨u,agree,last,du⟩ := paste (by positivity) ((sw N le_rfl).trans init.symm)
      dw (fun s hs => (dv s hs).2)
    refine ⟨u,?_,by rw [Nat.cast_succ]; exact du⟩
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · rw [Nat.cast_succ,last,stop,Function.iterate_succ_apply']
    · exact (agree (Nat.cast_le.mpr (Nat.le_of_lt_succ lt))).trans
        (sw i (Nat.le_of_lt_succ lt))

end ThreeBody.PredictionTarget
