module

public import ThreeBody
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-175. Independent implications for the nonlinear word, change of
units and final readout. No hypothesis here asserts PSPACE-hardness. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterAudit

-- Transport each defect directly to the target step. The local bound
-- is only required inside the tube; staying there is a conclusion.
theorem accumulate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) (seed : E) (A : ℕ → E →ₗ[ℝ] E) (P : ℕ → ℕ → E →ₗ[ℝ] E)
    (N : ℕ) (K R d : ℝ) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (start : ‖e 0 - seed‖ ≤ d)
    (step : ∀ i < N, ‖e i‖ ≤ R → ‖e (i+1) - A i (e i)‖ ≤ d)
    (diag : ∀ j ≤ N, ∀ x, P j j x = x)
    (next : ∀ j ≤ N, ∀ i < j, ∀ x, P i j x = P (i+1) j (A i x))
    (bound : ∀ j ≤ N, ∀ i ≤ j, ∀ x, ‖P i j x‖ ≤ K * ‖x‖)
    (small : K * ‖seed‖ + (N+1 : ℝ) * (K*d) ≤ R) :
    ∀ j ≤ N, ‖e j‖ ≤ R ∧ ‖e j - P 0 j seed‖ ≤ (j+1 : ℝ) * (K*d) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have transport (i : ℕ) (hi : i ≤ j) :
        ‖P i j (e i) - P 0 j seed‖ ≤ (i+1 : ℝ) * (K*d) := by
      induction i with
      | zero =>
        rw [← map_sub, Nat.cast_zero, zero_add, one_mul]
        exact (bound j hj 0 hi _).trans (mul_le_mul_of_nonneg_left start hk)
      | succ i prev =>
        have earlier := ih i hi (by omega)
        have lim := step i (by omega) earlier.1
        refine (norm_sub_le_norm_sub_add_norm_sub _ (P i j (e i)) _).trans ?_
        have inc : ‖P (i+1) j (e (i+1)) - P i j (e i)‖ ≤ K*d := by
          rw [next j hj i hi, ← map_sub]
          exact (bound j hj _ hi _).trans (mul_le_mul_of_nonneg_left lim hk)
        refine (add_le_add inc (prev (by omega))).trans ?_
        push_cast
        exact le_of_eq (by ring)
    have close := transport j le_rfl
    rw [diag j hj] at close
    refine ⟨?_,close⟩
    have mono := mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hj) 1) (mul_nonneg hk hd)
    have near := norm_add_le (e j - P 0 j seed) (P 0 j seed)
    rw [sub_add_cancel] at near
    linarith [bound j hj 0 (Nat.zero_le j) seed]

theorem scale_length {d : ℕ} (x y : Vec d) {a : ℝ} (ha : 0 < a) :
    separation (fun k => a*x k) (fun k => a*y k) = a * separation x y := by
  unfold separation
  simp only [← mul_sub,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

-- Claim E.5, with an arbitrary final time F and original time b*F.
theorem rescale {d : ℕ} {x v : Path d} {m : Body → ℝ} {a b F : ℝ}
    (ha : 0 < a) (hb : 0 < b) (sol : Solves m (Set.Icc 0 (b*F)) x v) :
    Solves (fun i => a^3*b^2*m i) (Set.Icc 0 F)
      (fun t i k => a*x (b*t) i k) (fun t i k => a*b*v (b*t) i k) := by
  have time (t) (ht : t ∈ Set.Icc 0 F) : b*t ∈ Set.Icc 0 (b*F) :=
    ⟨mul_nonneg hb.le ht.1,mul_le_mul_of_nonneg_left ht.2 hb.le⟩
  refine ⟨fun i => mul_pos (by positivity) (sol.positive i),?_,?_,?_⟩
  · intro t ht i j ij
    rw [scale_length _ _ ha]
    exact mul_pos ha (sol.apart _ (time t ht) i j ij)
  · intro t ht i k
    convert! ((sol.velocity _ (time t ht) i k).comp t
      ((hasDerivAt_id' t).const_mul b)).const_mul a using 1
    ring
  · intro t ht i k
    convert! ((sol.gravity _ (time t ht) i k).comp t
      ((hasDerivAt_id' t).const_mul b)).const_mul (a*b) using 1
    simp only [accel,scale_length _ _ ha,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · ring
    · rw [← mul_sub, mul_pow]
      field_simp

-- A coarse version of (477) is enough. q = 2^n, u = |last gap|,
-- D is in Theorem 1 units, and z is the answer divided by the threshold.
theorem readout (V : Bool) {q u D z : ℝ} (big : 128 ≤ q)
    (last : 1/2 ≤ (if V then q^12 else q^7)*u ∧
      (if V then q^12 else q^7)*u ≤ 5)
    (physical : 26 ≤ q^9*u*D ∧ q^9*u*D ≤ 28)
    (approx : D ≤ q*z ∧ z ≤ 2*q*D) : 1 < z ↔ V = true := by
  have pos : 0 < q := by linarith
  have hD : 0 ≤ D := by
    by_contra! neg
    have hu : 0 < u := pos_of_mul_pos_right (by linarith [last.1] :
      0 < (if V then q^12 else q^7)*u) (by split <;> positivity)
    linarith [mul_neg_of_pos_of_neg (by positivity : 0 < q^9*u) neg, physical.1]
  cases V
  · simp only [Bool.false_eq_true, ↓reduceIte] at last ⊢
    have h := mul_le_mul_of_nonneg_right last.1 (by positivity : 0 ≤ q^2*D)
    have f : q*(2*q*D) ≤ 112 := by linarith [physical.2]
    have hz := mul_le_mul_of_nonneg_left approx.2 pos.le
    constructor
    · intro high
      linarith [mul_lt_mul_of_pos_left high pos]
    · simp
  · simp only [↓reduceIte] at last ⊢
    have h := mul_le_mul_of_nonneg_right last.2 hD
    have f := mul_le_mul_of_nonneg_right physical.1 (by positivity : 0 ≤ q^3)
    have q3 : q ≤ q^3 := by nlinarith [mul_nonneg pos.le (show 0 ≤ q^2-1 by nlinarith)]
    exact ⟨fun _ => trivial,fun _ => by
      by_contra! low
      linarith [approx.1,mul_le_mul_of_nonneg_left low pos.le]⟩

theorem factor {L n : ℕ} (size : L ≤ n^5) :
    (2:ℝ)^((L:ℝ)^(1/(5:ℝ))) ≤ 2^n := by
  have h : (L:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast size
  have r := Real.rpow_le_rpow (Nat.cast_nonneg L) h (show (0:ℝ) ≤ 1/5 by norm_num)
  rw [one_div,← show ((5:ℕ):ℝ) = 5 by norm_num,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by decide : (5:ℕ) ≠ 0)] at r
  rw [← Real.rpow_natCast,one_div]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) r

end ThreeBody.EncounterAudit
