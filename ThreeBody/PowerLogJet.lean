module

public import ThreeBody.PowerLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebra of finite parameter jets with coefficients in the power-log
basis. We use derivatives here, so products carry binomial factors. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Filter Topology Finset Metric

theorem zero_mem : D ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num)

theorem project {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p : E →L[ℂ] ℂ) {f : ℂ → E} (d : DifferentiableOn ℂ f D) (n : ℕ) :
    iteratedDeriv n (fun z => p (f z)) 0 = p (iteratedDeriv n f 0) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih (d.deriv isOpen_ball)]
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [zero_mem] with z hz
    exact (p.hasFDerivAt.comp_hasDerivAt z
      (d.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv

abbrev Scalar := ℝ → ℂ → ℂ
def jet (f : Scalar) (n : ℕ) (t : ℝ) := iteratedDeriv n (f t) 0

structure Known (n : ℕ) (f : Scalar) : Prop where
  analytic : ∀ t ≥ 0, AnalyticAt ℂ (f t) 0
  rows : ∀ i ≤ n, Rows 0 i (jet f i)

namespace Known
variable {f g : Scalar} {n : ℕ}

theorem const (n : ℕ) (c : ℂ) (hc : c ∈ K) : Known n (fun _ _ => c) := by
  refine ⟨fun _ _ => analyticAt_const,fun i _ => ?_⟩
  exact .const (iteratedDeriv i (fun _ : ℂ => c) 0) (by
    rw [iteratedDeriv_const]; split <;> simp [hc])

theorem add (a : Known n f) (b : Known n g) : Known n (fun t z => f t z + g t z) := by
  refine ⟨fun t ht => (a.analytic t ht).add (b.analytic t ht),fun i hi => ?_⟩
  apply ((a.rows i hi).add (b.rows i hi)).congr
  intro t ht
  exact (iteratedDeriv_fun_add (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt).symm

theorem mul (a : Known n f) (b : Known n g) : Known n (fun t z => f t z * g t z) := by
  refine ⟨fun t ht => (a.analytic t ht).mul (b.analytic t ht),fun i hi => ?_⟩
  let p := fun k t => (i.choose k:ℂ)*jet f k t*jet g (i-k) t
  have r (k : ℕ) (hk : k ∈ range (i+1)) : Rows 0 i (p k) := by
    have := mem_range.mp hk
    exact (((a.rows k (by omega)).scale _ (natCast_mem _ (i.choose k))).mul
      (b.rows (i-k) (by omega))).widen (by omega)
  apply (Rows.sum _ r).congr
  intro t ht
  exact (iteratedDeriv_fun_mul (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt).symm

-- Remove the known middle terms of Leibniz's rule.
private theorem ends (a : Known n f) (b : Known n g)
    (p : Rows 0 (n+1) (jet (fun t z => f t z * g t z) (n+1))) :
    Rows 0 (n+1) (fun t => f t 0 * jet g (n+1) t + jet f (n+1) t * g t 0) := by
  let q := fun k t => ((n+1).choose (k+1):ℂ)*jet f (k+1) t*jet g (n+1-(k+1)) t
  have r (k : ℕ) (hk : k ∈ range n) : Rows 0 (n+1) (q k) := by
    have := mem_range.mp hk
    exact (((a.rows (k+1) (by omega)).scale _ (natCast_mem _ ((n+1).choose (k+1)))).mul
      (b.rows (n+1-(k+1)) (by omega))).widen (by omega)
  apply (p.sub (Rows.sum _ r)).congr
  intro t ht
  unfold jet
  rw [iteratedDeriv_fun_mul (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt,
    sum_range_succ, sum_range_succ']
  simp only [q,jet,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.sub_self,Nat.sub_zero,iteratedDeriv_zero]
  ring

theorem inv (a : Known n f) {c : ℂ} (hc : c ≠ 0) (m : c ∈ K) (e : ∀ t ≥ 0, f t 0 = c) :
    Known n (fun t z => (f t z)⁻¹) := by
  let g := fun t z => (f t z)⁻¹
  have d (t : ℝ) (ht : 0 ≤ t) : AnalyticAt ℂ (g t) 0 :=
    (a.analytic t ht).inv (by rw [e t ht]; exact hc)
  suffices ∀ i ≤ n, Rows 0 i (jet g i) from ⟨d,this⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact (Rows.const c⁻¹ (K.inv_mem m)).congr fun t ht => by simp [jet,g,e t ht]
    | succ i =>
      have u : Known i f := ⟨a.analytic,fun k hk => a.rows k (by omega)⟩
      have v : Known i g := ⟨d,fun k hk => ih k (by omega) (by omega)⟩
      have p : Rows 0 (i+1) (jet (fun t z => f t z * g t z) (i+1)) := by
        apply ((const (i+1) 1 K.one_mem).rows _ le_rfl).congr
        intro t ht
        apply EventuallyEq.iteratedDeriv_eq
        filter_upwards [(a.analytic t ht).continuousAt.eventually_ne
          (show f t 0 ≠ 0 by rw [e t ht]; exact hc)] with z hz
        exact (mul_inv_cancel₀ hz).symm
      apply (((ends u v p).sub ((a.rows _ hi).scale _ (K.inv_mem m))).scale _ (K.inv_mem m)).congr
      intro t ht
      change c⁻¹ * (f t 0 * jet g _ t + jet f _ t * (f t 0)⁻¹ - _) = _
      rw [e t ht]
      field_simp
      ring

theorem root (a : Known n f) (d : ∀ t ≥ 0, AnalyticAt ℂ (g t) 0)
    {c : ℂ} (hc : c ≠ 0) (m : c ∈ K) (e : ∀ t ≥ 0, g t 0 = c)
    (sq : ∀ t ≥ 0, ∀ z, g t z * g t z = f t z) : Known n g := by
  refine ⟨d,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact (Rows.const c m).congr fun t ht => by simp [jet,e t ht]
    | succ i =>
      have v : Known i g := ⟨d,fun k hk => ih k (by omega) (by omega)⟩
      have p := (a.rows (i+1) hi).congr (g:=jet (fun t z => g t z * g t z) (i+1))
        fun t ht => by simp only [jet,sq t ht]
      apply ((ends v v p).scale (2*c)⁻¹ (K.inv_mem (K.mul_mem (by simp) m))).congr
      intro t ht
      rw [e t ht]
      field_simp
      ring

theorem shift_of_analytic {t : ℝ} (a : AnalyticAt ℂ (f t) 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun z => z * f t z) 0 = (n+1:ℂ)*jet f n t := by
  change iteratedDeriv (n+1) (fun z => id z * f t z) 0 = _
  rw [iteratedDeriv_fun_mul (f:=id) analyticAt_id.contDiffAt
    a.contDiffAt,sum_range_succ',sum_range_succ']
  have e : ∀ k : ℕ, iteratedDeriv (k+1+1) (id : ℂ → ℂ) 0 = 0 := by
    intro k
    simp [iteratedDeriv_id]
  simp [e,jet]

theorem shift (a : Known n f) (t : ℝ) (ht : 0 ≤ t) :
    iteratedDeriv (n+1) (fun z => z * f t z) 0 = (n+1:ℂ)*jet f n t :=
  shift_of_analytic (a.analytic t ht) n

end Known
end ThreeBody.Escape.Coupling.Deform
