module

public import ThreeBody.ReturnMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Necessity of signed moment cancellation after a fixed
change of observation scale. There is no uniformity in the launch. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc BlockLearn BlockCheck PredictionTarget Filter Topology Metric Finset
open scoped NNReal

namespace Series
namespace Moment
variable {k n : ℕ} {u : Fin k → Five} {c : Fin k → ℝ} {ε : ℝ}

theorem higher (he : 0 ≤ ε) (small : ∀ i, ‖u i‖ ≤ 1/4)
    (size : ∀ i, |c i| ≤ 2^k * ε) (kn : k ≤ n) (b : Fin n → Fin 5) :
    |∑ i, c i * ∏ t, u i (b t)| ≤ ε := by
  rw [← Real.norm_eq_abs]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin k, (2^k * ε) * (1/4:ℝ)^k := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_prod,Real.norm_eq_abs]
      apply mul_le_mul (size i) _ (by positivity) (by positivity)
      apply le_trans _ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) kn)
      simpa using prod_le_prod₀ (s := univ) (fun t _ => norm_nonneg (u i (b t)))
        (fun t _ => (norm_le_pi_norm _ _).trans (small i))
    _ ≤ ε := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have le : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      apply (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq
      calc
        _ = (2 * 2 * (1/4:ℝ))^k * ε := by rw [mul_pow,mul_pow]; ring
        _ = ε := by norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem expand (A : Five [×n]→L[ℝ] E) (x : Five) :
    A (fun _ => x) = ∑ b : Fin n → Fin 5, (∏ t, x (b t)) • A (fun t => axis (b t)) := by
  have e : ∑ i, x i • axis i = x := by
    funext a
    simp [axis,Pi.single_apply]
  have eq := A.map_sum (α := fun _ => Fin 5) (fun _ i => x i • axis i)
  simp only [e] at eq
  rw [eq]
  exact sum_congr rfl fun b _ => A.map_smul_univ _ _

theorem order_bound (A : Five [×n]→L[ℝ] E) {s : ℝ} (hs : 0 < s)
    (he : 0 ≤ ε) (mom : ∀ b : Fin n → Fin 5, |∑ i, c i * ∏ t, u i (b t)| ≤ ε) :
    ‖∑ i, c i • A (fun _ => s • u i)‖ ≤ ‖A‖ * (5*s)^n * ε := by
  have e (i) : A (fun _ => s • u i) = s^n • A (fun _ => u i) := by
    simpa using A.map_smul_univ (fun _ => s) (fun _ => u i)
  simp_rw [e,expand A,smul_sum]
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin n → Fin 5, ε * (s^n * ‖A‖) := by
      refine sum_le_sum fun b _ => ?_
      have eq (i) : c i • s^n • (∏ t, u i (b t)) • A (fun t => axis (b t)) =
          (c i * ∏ t, u i (b t)) • s^n • A (fun t => axis (b t)) := by
        rw [mul_smul,smul_comm (s^n)]
      simp_rw [eq,← sum_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hs n)]
      apply mul_le_mul (mom b) _ (by positivity) he
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [axis,Pi.norm_single] using A.le_opNorm (fun t => axis (b t))
    _ = _ := by simp [mul_pow]; ring

end Moment

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {F : Five → Record}

theorem analytic_cancels {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Five → E} (a : AnalyticAt ℝ f 0) :
    ∃ (s C : ℝ) (U : Set Five), 0 < s ∧ 0 ≤ C ∧ U ∈ 𝓝 0 ∧
      ∀ (k : ℕ) (w : Fin k → Five), (∀ d, w d ∈ U) →
        Cancels (fun d => s⁻¹ • w d) (fun d => f (w d)) C := by
  obtain ⟨p,R,h⟩ := a
  obtain ⟨r,hr,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  let s : ℝ := r / 5
  have hs : 0 < s := by unfold s; positivity
  let U := {z : Five | z ∈ eball 0 R ∧ ‖s⁻¹ • z‖ ≤ 1/4}
  have hu : U ∈ 𝓝 0 := by
    have t := (show Continuous (fun z : Five => s⁻¹ • z) by fun_prop).tendsto 0
    rw [smul_zero] at t
    exact inter_mem (eball_mem_nhds _ h.r_pos)
      ((t.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/4))).mono
        fun _ hz => mem_closedBall_zero_iff.mp hz)
  have sum := (p.summable_norm_mul_pow (lt.trans_le h.r_le)).hasSum
  refine ⟨s,∑' n, ‖p n‖ * (r:ℝ)^n,U,hs,tsum_nonneg (fun _ => by positivity),hu,?_⟩
  intro k w inside c ε he size mom
  let u (d : Fin k) := s⁻¹ • w d
  have eq (d) : s • u d = w d := smul_inv_smul₀ hs.ne' _
  have series (d) : HasSum (fun n => c d • p n (fun _ => s • u d))
      (c d • f (w d)) := by
    rw [eq]
    simpa only [zero_add] using (h.hasSum (inside d).1).const_smul (c d)
  apply (hasSum_sum (s := univ) (fun d _ => series d)).norm_le_of_bounded (sum.mul_right ε)
  intro n
  have all (b : Fin n → Fin 5) : |∑ d, c d * ∏ t, u d (b t)| ≤ ε := by
    rcases le_total n k with hn|hn
    · exact mom n hn b
    exact Moment.higher he (fun d => (inside d).2) size hn b
  simpa only [show 5*s = (r:ℝ) by unfold s; ring] using Moment.order_bound (p n) hs he all

theorem States.moments (a : States S x P F) : ∃ s : ℝ, 0 < s ∧ Moments S x (s⁻¹ • P) := by
  obtain ⟨s,C,U,hs,hc,hu,test⟩ := analytic_cancels a.hol
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  refine ⟨s,hs,_,C,a.matchAt.and (t.eventually hu),hc,?_⟩
  intro k i inside j _ c ε he size mom
  let y (d : Fin k) := S^[(i d).val] x
  have same : (∑ d, c d • F (obs P x (y d))) j = ∑ d, c d • (S^[j] (y d)).val := by
    change atTime j (∑ d, c d • F (obs P x (y d))) = _
    rw [map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [map_smul]
    exact congrArg (c d • ·) ((inside d).1 _ rfl j)
  rw [← same]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ j).trans
    (test k (fun d => obs P x (y d)) (fun d => (inside d).2) c ε he size mom)

theorem moments_iff : (∃ s : ℝ, 0 < s ∧ Moments S x (s⁻¹ • P)) ↔ ∃ F, States S x P F := by
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨G,g⟩ := h.windows.states
    let D := s⁻¹ • (1 : Matrix5)
    have hol : AnalyticAt ℝ G (D 0) := by rw [map_zero]; exact g.hol
    exact ⟨G ∘ D,hol.comp (D.analyticAt 0),g.matchAt⟩
  rintro ⟨F,f⟩
  exact f.moments

theorem Secant.rescale {v : Five} (a : Secant S x P v) {s : ℝ} (hs : 0 < s) :
    Secant S x (s⁻¹ • P) v := by
  obtain ⟨i,c,pos,t,d⟩ := a
  refine ⟨i,fun n => c n * s,fun n => mul_nonneg (pos n) hs.le,t,d.congr' ?_⟩
  filter_upwards with n
  simp only [obs,observe,smul_apply,mul_smul,smul_inv_smul₀ hs.ne']

end Series

open Series

def MomentReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧
    ∃ P, Moments S x P ∧ ∀ b, Secant S x P (axis b)

variable {q : Query} {σ : ℚ}

theorem MomentReturns.windows (h : MomentReturns q σ) : WindowReturns q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,t,a⟩ := h
  exact ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,t.windows,a⟩

theorem SeriesReturns.moments (h : SeriesReturns q σ) : MomentReturns q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,F,f,a⟩ := h
  obtain ⟨s,hs,t⟩ := f.moments
  exact ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,_,t,fun b => (a b).rescale hs⟩

theorem moments_predict : ReturnCell.Prediction MomentReturns := by
  obtain ⟨e,run⟩ := windows_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart geom.windows

end ThreeBody.ReturnRows
