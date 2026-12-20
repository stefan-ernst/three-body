module

public import ThreeBody.PredictionTarget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Only one extra finite condition is needed for *uniform*
confinement: a bound on the 21 rational trial samples at precision zero.
Certificates for different dates need not share any internal data. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck Spatial Spatial.Clip Set

def TrialBound (C : ℕ) (T : ℚ) (c : Candidate) : Prop :=
  ∀ i, |c.sample |T| i| ≤ (C : ℚ)

theorem graph_close {q : Query} {c : Candidate}
    (ok : check q c = some c.answer)
    {x v : Path 3} (arc : Arc q.input x v q.T) :
    ‖graph (x q.T) (v q.T) - c.cores.state c.rate |(q.T:ℝ)|‖ ≤ 1 := by
  obtain ⟨⟨date,_,rad,_⟩,_,_,_,⟨cert⟩⟩ := evidence q c ok
  have ht : |(q.T : ℝ)| ∈ Icc 0 (c.horizon : ℝ) :=
    ⟨abs_nonneg _,by exact_mod_cast date⟩
  have close : ‖graph (x q.T) (v q.T) - c.cores.state c.rate |(q.T:ℝ)|‖ < (c.r:ℝ) := by
    by_cases h : (q.T : ℝ) < 0
    · have f := (arc_iff (neg_nonneg.mpr h.le)).mp arc.reverse
      simp only [abs_of_neg h,decide_eq_true h] at cert ht ⊢
      simpa [trace,sign] using cert.track ht f
    · have f := (arc_iff (le_of_not_gt h)).mp arc
      simp only [abs_of_nonneg (le_of_not_gt h),decide_eq_false h] at cert ht ⊢
      simpa [trace,sign] using cert.track ht f
  have r : (c.r:ℝ) ≤ 1 := by
    have h : q.tolerance ≤ 1 := by
      rw [Query.tolerance,div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by decide) (n := q.p)]
    exact_mod_cast rad.trans h
  exact close.le.trans r

theorem trial_iff {C : ℕ} {T : ℚ} {c : Candidate} :
    TrialBound C T c ↔ ‖c.cores.state c.rate |(T:ℝ)|‖ ≤ (C : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  unfold TrialBound
  apply forall_congr'
  intro i
  rw [Real.norm_eq_abs,← Rat.cast_abs,← sample_eq c _ (abs_nonneg _)]
  norm_cast

theorem graph_bound {q : Query} {c : Candidate} {C : ℕ}
    (ok : check q c = some c.answer) (small : TrialBound C q.T c)
    {x v : Path 3} (arc : Arc q.input x v q.T) :
    ‖graph (x q.T) (v q.T)‖ ≤ (C : ℝ) + 1 := by
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (graph_close ok arc) (trial_iff.mp small))

/-- The first acceptance can precede the index used to prove success.
No bound on that earlier candidate's parameters is needed here. -/
theorem trial_of_arc {q : Query} {c : Candidate} {C : ℕ}
    (ok : check q c = some c.answer)
    {x v : Path 3} (arc : Arc q.input x v q.T)
    (small : ‖graph (x q.T) (v q.T)‖ ≤ (C : ℝ)) : TrialBound (C+1) q.T c := by
  have e := graph_close ok arc
  rw [norm_sub_rev] at e
  rw [trial_iff,Nat.cast_add,Nat.cast_one,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e small)

private theorem real_bound {H M : ℝ} {x v : Path 3} {m : Body → ℝ}
    (pos : 0 < H) (s : Solves m (Icc (-H) H) x v)
    (rat : ∀ T : ℚ, |(T:ℝ)| ≤ H → ‖graph (x T) (v T)‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (-H) H) : ‖graph (x t) (v t)‖ ≤ M := by
  have cont : ContinuousAt (fun u => graph (x u) (v u)) t := by
    apply continuousAt_pi.mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e)
    · exact (s.velocity t ht i k).continuousAt
    · exact (s.gravity t ht i k).continuousAt
    · have ne : left e ≠ right e := by fin_cases e <;> decide
      exact ((s.distance_deriv ht ne).fun_inv (s.apart t ht _ _ ne).ne').continuousAt
  have dense : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have mem : t ∈ closure (Ioo (-H) H ∩ range ((↑) : ℚ → ℝ)) := by
    apply closure_minimal (dense.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rwa [closure_Ioo (by linarith : -H ≠ H)]
  apply ContinuousWithinAt.closure_le mem cont.norm.continuousWithinAt continuousWithinAt_const
  rintro _ ⟨h, T, rfl⟩
  exact rat T (abs_le.mpr ⟨h.1.le,h.2.le⟩)

def Successful (A : Algorithm) (Q : Polynomial ℕ) (μ : ℚ) (C B : ℕ) (y : Launch) :=
  ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ, ∃ c,
    Paid A Q B μ y T p c ∧ (p = 0 → TrialBound C T c)

/-- In particular neither `Solves` nor a positive clearance on an
existing interval is a premise. Two endpoint calls suffice for existence. -/
theorem interval_input {A : Algorithm} {Q : Polynomial ℕ} {mass : Body → ℚ} {D : ℚ}
    {C B : ℕ} {x₀ v₀ : Points} (pos : 0 < D)
    (ok : ∀ T : ℚ, |T| ≤ D → ∀ p : ℕ, ∃ c,
       PaidQuery A Q B ⟨mass,x₀,v₀,T,p⟩ c ∧ (p = 0 → TrialBound C T c)) :
    ThroughInput A Q mass (C+1) (1/(C+1)) B x₀ v₀ D := by
  let a := (⟨mass,x₀,v₀,0,0⟩ : Query).input
  let H : ℝ := D
  have hp : 0 < H := by unfold H; exact_mod_cast pos
  have mem (T : ℚ) (h : |T| ≤ D) : (T:ℝ) ∈ domain a := by
    obtain ⟨c,paid,_⟩ := ok T h 0
    obtain ⟨x,v,arc,_⟩ := BlockCheck.sound _ _ paid.1
    exact ⟨x,v,arc⟩
  have left : -H ∈ domain a := by
    simpa [H] using mem (-D) (by rw [abs_neg,abs_of_pos pos])
  have right := mem D (abs_of_pos pos).le
  have sub : Icc (-H) H ⊆ domain a := (Clip.interval a).out left right
  have zero : 0 ∈ Icc (-H) H := ⟨neg_nonpos.mpr hp.le,hp.le⟩
  obtain ⟨x,v,s,hx,hv⟩ := Clip.maximal (sub zero)
  have sol : Solves a.m (Icc (-H) H) x v :=
    ⟨s.positive,fun t h => s.apart t (sub h),fun t h => s.velocity t (sub h),
      fun t h => s.gravity t (sub h)⟩
  have arc (T : ℚ) (h : |T| ≤ D) (p : ℕ) :
      Arc (⟨mass,x₀,v₀,T,p⟩ : Query).input x v T :=
    restrict_motion s hx hv (prefix_mem (mem T h))
  refine ⟨x,v,sol,hx,hv,?_,?_⟩
  · intro t ht
    have bound : ‖graph (x t) (v t)‖ ≤ (C : ℝ) + 1 := by
      refine real_bound hp sol ?_ t ht
      intro T h
      have le : |T| ≤ D := by unfold H at h; exact_mod_cast h
      obtain ⟨c,paid,small⟩ := ok T le 0
      exact graph_bound paid.1 (small rfl) (arc T le 0)
    constructor
    · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (norm_le_pi_norm (graph (x t) (v t)) (.inl i)).trans bound
    · intro i j ij
      have gap := sol.apart t ht i j ij
      have inv := (norm_le_pi_norm (graph (x t) (v t)) (.inr (edgeId i j))).trans bound
      rw [reciprocal _ _ i j ij,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gap),← one_div] at inv
      rw [div_le_iff₀ gap,mul_comm] at inv
      exact (div_le_iff₀ (by positivity)).mpr inv
  · intro T ht p
    obtain ⟨c,paid,_⟩ := ok T ht p
    obtain ⟨u,w,_,uniq,err⟩ := BlockCheck.sound _ _ paid.1
    obtain ⟨ex,ev⟩ := uniq _ _ (arc T ht p) _ right_mem_uIcc
    rw [ex,ev] at err
    exact ⟨c,paid,err⟩

theorem interval_through {A : Algorithm} {Q : Polynomial ℕ} {μ D : ℚ}
    {C B : ℕ} {y : Launch} (pos : 0 < D)
    (ok : ∀ T : ℚ, |T| ≤ D → ∀ p : ℕ, ∃ c,
       Paid A Q B μ y T p c ∧ (p = 0 → TrialBound C T c)) :
    Through A Q μ (C+1) (1/(C+1)) B y D :=
  interval_input (mass := masses μ) (x₀ := centered μ y 0) (v₀ := centered μ y 1) pos ok

theorem interval_of_checks {A : Algorithm} {Q : Polynomial ℕ} {μ : ℚ}
    {C B : ℕ} {y : Launch} (ok : Successful A Q μ C B y) :
    Predicts A Q μ (C+1) (1/(C+1)) B y :=
  interval_through (D := horizon B) (by unfold horizon; positivity) ok

end ThreeBody.PredictionTarget
