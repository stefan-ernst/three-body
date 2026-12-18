module

public import ThreeBody.ReturnRecord
import Mathlib.Tactic.Positivity

/-! TB-98. A sufficiently small launch direction keeps the full
progression in the near-identity region. Its averaged differential
is invertible, even after passage to a limit. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget Filter Topology Metric Mixed

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {F : Five → Record}
  {i : ℕ → ℕ} {u : Five} {A : Read}

def jac (P : Rows5) (F : Five → Record) (A : Read) (w : Five) : Matrix5 :=
  (P.comp A).comp (fderiv ℝ F w)

def Along (i : ℕ → ℕ) (A : Read) : Prop :=
  ∀ f, Tendsto (fun n => mean (i n) n f) tailFilter (𝓝 (A f))

def Last (i : ℕ → ℕ) (E : Read) : Prop :=
  ∀ f : Record, Tendsto (fun n => f (2^n*i n)) tailFilter (𝓝 (E f))

theorem limits (i : ℕ → ℕ) : ∃ A E, Along i A ∧ Last i E := by
  obtain ⟨A,ha⟩ := limitRead (fun n => mean (i n) n) (fun n => mean_norm _ n)
  obtain ⟨E,he⟩ := limitRead (fun n => atTime (2^n*i n)) (fun _ f => f.norm_coe_le_norm _)
  exact ⟨A,E,ha,he⟩

theorem Along.unit (ha : Along i A)
    (small : ∀ᶠ n in atTop, ∀ k < 2^n, ‖slope P F (k*i n) - 1‖ ≤ 1/2) :
    IsUnit (jac P F A 0) := by
  have le : ‖jac P F A 0 - 1‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    let f := fderiv ℝ F 0 v
    have t := ((P.continuous.tendsto _).comp (ha f)).sub_const v
    apply le_of_tendsto t.norm
    filter_upwards [small.filter_mono tail_le] with n hn
    have bd (k : ℕ) (hk : k < 2^n) :
        ‖P (f (k*i n)) - v‖ ≤ 1/2 * ‖v‖ :=
      ((slope P F (k*i n) - 1).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hn k hk) (norm_nonneg _))
    simpa only [Function.comp_apply,mean_apply,map_smul,map_sum] using!
      average_bound n _ v _ bd
  have lt : ‖1 - jac P F A 0‖ < 1 := by
    rw [norm_sub_rev]
    exact le.trans_lt (by norm_num)
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one lt

namespace States
variable (a : States S x P F)
include a

theorem progression {j : ℕ}
    (eq : ∀ l : ℕ, F (obs P x (S^[j] x)) l = (S^[l] (S^[j] x)).val)
    (k : ℕ) : dist (S^[k*j] x) x ≤ (k:ℝ) * ‖F (obs P x (S^[j] x)) - F 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul (k:ℝ),one_mul,add_comm ((k:ℝ) * ‖_‖)]
    apply (dist_triangle _ (S^[k*j] x) _).trans
    refine add_le_add ?_ ih
    rw [Nat.succ_mul,Function.iterate_add_apply]
    have bd := (F (obs P x (S^[j] x)) - F 0).norm_coe_le_norm (k*j)
    rw [sub_apply,eq,a.initial,← dist_eq_norm] at bd
    exact bd

theorem short (c : Continuous S) (rays : ∀ u, ∃ i, Ray S x P i u) :
    ∀ᶠ u in 𝓝 (0:Five), ∀ i, Ray S x P i u →
      ∀ᶠ n in atTop, ∀ k < 2^n, ‖slope P F (k*i n) - 1‖ ≤ 1/2 := by
  have near := (a.near c rays).eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp near)
  have t := (fderiv ℝ F 0).continuous.tendsto 0
  rw [map_zero] at t
  filter_upwards [t.eventually (ball_mem_nhds _ he)] with v hv
  intro j r
  filter_upwards [r.1.eventually a.matchAt,(a.variation r).eventually
    (isOpen_ball.mem_nhds hv)] with n hn small
  intro k hk
  have close : S^[k*j n] x ∈ ball x ε := by
    rw [mem_ball]
    have le : (k:ℝ) ≤ scale n := by unfold scale; exact_mod_cast hk.le
    have h := mem_ball_zero_iff.mp small
    rw [norm_smul,Real.norm_of_nonneg (by unfold scale; positivity)] at h
    exact (a.progression (hn _ rfl) k).trans_lt
      ((mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt h)
  exact (mem_ball_iff_norm.mp (sub close (k*j n) rfl)).le

end States
end ThreeBody.ReturnRows.Series
