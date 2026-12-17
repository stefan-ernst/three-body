module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56. A rational disk argument at a prescribed date and a first-exit
test for a compressed residual. No bound on the unknown path is an input
to the test. Existence through the date is assumed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.CappedDate
open Set Real

def clock (K σ : ℝ) := log (1+K) - log (1+K*exp (-σ))
def pace (K σ : ℝ) := K*exp (-σ)/(1+K*exp (-σ))

theorem rates {K : ℝ} (h : 0 < K) (σ : ℝ) :
    HasDerivAt (clock K) (pace K σ) σ ∧
    HasDerivAt (pace K) (pace K σ ^ 2 - pace K σ) σ := by
  have d := ((hasDerivAt_id' σ).neg.exp).const_mul K
  have hn : 1 + K*exp (-σ) ≠ 0 := by positivity
  constructor
  · convert (((d.const_add 1).log hn).const_sub (log (1+K))) using 1
    · rfl
    simp only [Pi.neg_apply]
    unfold pace
    ring
  · convert (d.div (d.const_add 1) hn) using 1
    · rfl
    simp only [Pi.neg_apply]
    unfold pace
    field_simp
    ring

/-- `D` may be any positive rational, in particular `2^k`.
The disk map is `σ = -log(1-x)/m`. -/
theorem target {A D : ℝ} (ha : 0 ≤ A) (hd : 0 < D) {m : ℕ} (hm : 0 < m) :
    let K := A + (1+A)/D
    let x := 1 - ((D*K)^m)⁻¹
    x ∈ Ico (0:ℝ) 1 ∧ clock K (-log (1-x)/m) = log (1+A) := by
  let K := A + (1+A)/D
  have hk : 0 < K := by unfold K; positivity
  have hdk : 1 ≤ D*K := by
    unfold K
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    linarith [mul_nonneg hd.le ha]
  refine ⟨⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hdk)),
    sub_lt_self _ (by positivity)⟩,?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [sub_sub_cancel,log_inv,neg_neg,log_pow,mul_div_cancel_left₀ _ hm',
    clock,exp_neg,exp_log (by positivity),← log_div (by positivity) (by positivity)]
  congr 1
  change (1+K)/(1+K*(D*K)⁻¹) = 1+A
  field_simp
  unfold K
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Finset in
/-- For a candidate of degree `< N`, use `n = N-1`, since differentiating
loses one low coefficient. The high coefficients need no smallness. -/
theorem residual (r : ℕ → E) {x u ε : ℝ} {n l : ℕ}
    (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε)
    (low : ∑ i ∈ range n, ‖r i‖^2 ≤ ε^2) (hn : n ≤ l) :
    ‖∑ i ∈ range l, x^i • r i‖ ≤
      n*ε + u^n * ∑ i ∈ Ico n l, ‖r i‖ := by
  rw [← sum_range_add_sum_Ico _ hn]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have h (i : ℕ) (hi : i ∈ range n) : ‖x^i • r i‖ ≤ ε := by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hx i)]
      have hb : ‖r i‖^2 ≤ ε^2 :=
        (single_le_sum (f := fun j => ‖r j‖^2) (fun _ _ => sq_nonneg _) hi).trans low
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx (hxu.trans hu))).trans
        (le_of_sq_le_sq hb he)
    simpa using sum_le_sum h
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hx i)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hx (hxu.trans hu)
      (mem_Ico.mp hi).1).trans (pow_le_pow_left₀ hx hxu n)) (norm_nonneg _)

/-- The residual is in `τ = -log(1-x)`, so the Grönwall charge is
proportional to depth rather than the reciprocal distance to the rim. -/
theorem verify {f g g' : ℝ → E} {F : E → E} {T B δ ε : ℝ} {K : NNReal}
    (ht : 0 ≤ T) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (df : ∀ t ∈ Ico 0 T, HasDerivAt f (F (f t)) t)
    (dg : ∀ t ∈ Ico 0 T, HasDerivAt g (g' t) t)
    (init : dist (f 0) (g 0) ≤ δ)
    (res : ∀ t ∈ Ico 0 T, dist (g' t) (F (g t)) ≤ ε)
    (size : ∀ t ∈ Ico 0 T, ‖g t‖ ≤ B)
    (lip : LipschitzOnWith K F (Metric.closedBall 0 (B+1)))
    (small : gronwallBound δ K ε T < 1) :
    dist (f T) (g T) ≤ gronwallBound δ K ε T := by
  have step (u : ℝ) (hu : u ∈ Icc 0 T)
      (safe : ∀ t ∈ Ico 0 u, dist (f t) (g t) < 1) :
      dist (f u) (g u) ≤ gronwallBound δ K ε u := by
    have sub : Ico 0 u ⊆ Ico 0 T := Ico_subset_Ico_right hu.2
    have inside (t : ℝ) (h : t ∈ Ico 0 u) : f t ∈ Metric.closedBall (0:E) (B+1) := by
      rw [Metric.mem_closedBall]
      have := dist_triangle (f t) (g t) 0
      rw [dist_zero_right (g t)] at this
      linarith [safe t h,size t (sub h)]
    have bound := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ => F) (s := fun _ => Metric.closedBall 0 (B+1))
      (f' := fun t => F (f t)) (g' := g') (εf := 0)
      (fun _ _ => lip) (hf.mono (Icc_subset_Icc_right hu.2))
      (fun t h => (df t (sub h)).hasDerivWithinAt) (fun _ _ => (dist_self _).le) inside
      (hg.mono (Icc_subset_Icc_right hu.2)) (fun t h => (dg t (sub h)).hasDerivWithinAt)
      (fun t h => res t (sub h)) (fun t h => by
        rw [Metric.mem_closedBall,dist_zero_right]; linarith [size t (sub h)])
      init u (right_mem_Icc.mpr hu.1)
    simpa using bound
  apply step T (right_mem_Icc.mpr ht)
  intro t h
  by_contra! bad
  let S := {u ∈ Icc 0 T | 1 ≤ dist (f u) (g u)}
  have closed : IsClosed S := by
    simp only [S,dist_eq_norm]
    exact isClosed_Icc.isClosed_le continuousOn_const (hf.sub hg).norm
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  obtain ⟨u,hu,minimal⟩ := compact.exists_isLeast ⟨t,Ico_subset_Icc_self h,bad⟩
  have before (v : ℝ) (hv : v ∈ Ico 0 u) : dist (f v) (g v) < 1 :=
    lt_of_not_ge fun hh => hv.2.not_ge (minimal ⟨⟨hv.1,hv.2.le.trans hu.1.2⟩,hh⟩)
  exact small.not_ge (hu.2.trans ((step u hu.1 before).trans
    (gronwallBound_mono hd he K.coe_nonneg hu.1.2)))

end ThreeBody.CappedDate
