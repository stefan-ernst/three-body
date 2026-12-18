module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-68. Tensor Bernstein concentration on the signed unit cube.
Keep the bits separate: grouping strings with equal means would recover
the binomial coefficients. A fixed exponential tilt per sign pays for
the off-chart weight even when the off-chart polynomial is large. -/

@[expose] public noncomputable section
namespace ThreeBody.Chart.Bits

def sign (b : Bool) : ℝ := if b then 1 else -1

def prob (x : ℝ) (b : Bool) : ℝ := (1 + sign b * x) / 2

private theorem prob_nonneg {x : ℝ} (hx : |x| ≤ 1) (b : Bool) : 0 ≤ prob x b := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  cases b <;> simp [prob, sign] <;> linarith

variable {n : ℕ}

def mean (a : Fin n → Bool) : ℝ := (∑ j, sign (a j)) / n

def law (x : ℝ) (a : Fin n → Bool) : ℝ := ∏ j, prob x (a j)

private theorem law_sum (x : ℝ) (n : ℕ) : (∑ a : Fin n → Bool, law x a) = 1 := by
  have h : ∑ b, prob x b = 1 := by simp [prob, sign]; ring
  unfold law
  rw [← Fintype.sum_pow, h, one_pow]

private def tilt (x d s : ℝ) (b : Bool) :=
  Real.exp (d / 18 * (s * (x - sign b) - d))

/-- The linear term in the signed deviation cancels in expectation.
The tilt costs at most `d²/36` in the quadratic remainder. -/
private theorem mgf {x d s : ℝ} (hx : |x| ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hs : |s| ≤ 1) :
    ∑ b, prob x b * tilt x d s b ≤ 1 - d ^ 2 / 36 := by
  calc
    _ ≤ ∑ b, prob x b * (1 + d / 18 * (s * (x - sign b) - d) + d ^ 2 / 36) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg hx b)
      have hb : |sign b| = 1 := by cases b <;> simp [sign]
      have hz : |d / 18 * (s * (x - sign b) - d)| ≤ d / 6 := by
        rw [abs_mul, abs_of_pos (show 0 < d / 18 by positivity)]
        have hxd := (abs_sub x (sign b)).trans (add_le_add hx hb.le)
        have hxs := mul_le_mul hs hxd (abs_nonneg _) zero_le_one
        rw [← abs_mul] at hxs
        have h := (abs_sub (s * (x - sign b)) d).trans
          (add_le_add hxs ((abs_of_pos hd).le.trans hd'))
        exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d / 18)).trans (by linarith)
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hz.trans (by linarith)))).2
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [sq_abs] at hsq
      unfold tilt
      linarith
    _ = _ := by simp [prob, sign]; ring

private theorem tilt_large {x d s : ℝ} {a : Fin n → Bool} (hn : 0 < n) (hd : 0 < d)
    (ha : d ≤ s * (x - mean a)) : 1 ≤ ∏ j, tilt x d s (a j) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right ha hp.le
  unfold mean at h
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hp.ne'] at h
  unfold tilt
  rw [← Real.exp_sum, Real.one_le_exp_iff, ← Finset.mul_sum]
  refine mul_nonneg (by positivity) ?_
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem tilted_sum {x d s : ℝ} (hx : |x| ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hs : |s| ≤ 1) (n : ℕ) :
    ∑ a : Fin n → Bool, law x a * (∏ j, tilt x d s (a j)) ≤ (1 - d ^ 2 / 36) ^ n := by
  have h : 0 ≤ ∑ b, prob x b * tilt x d s b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (prob_nonneg hx b) (Real.exp_pos _).le
  have hpow := pow_le_pow_left₀ h (mgf hx hd hd' hs) n
  rw [Fintype.sum_pow] at hpow
  simpa only [law, Finset.prod_mul_distrib] using hpow

private theorem scalar_tail {x d : ℝ} (hx : |x| ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hn : 0 < n) :
    (∑ a : Fin n → Bool, if d ≤ |x - mean a| then law x a else 0) ≤
      2 * (1 - d ^ 2 / 36) ^ n := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (tilted_sum hx hd hd' (s := 1) (by simp) n)
    (tilted_sum hx hd hd' (s := -1) (by simp) n))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : ∀ s, 0 ≤ ∏ j, tilt x d s (a j) :=
    fun s => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have ha : 0 ≤ law x a := Finset.prod_nonneg fun _ _ => prob_nonneg hx _
  rw [← mul_add]
  split
  next he =>
    apply le_mul_of_one_le_right ha
    rcases le_abs.mp he with he | he
    · exact le_add_of_le_of_nonneg (tilt_large hn hd (by simpa using he)) (h _)
    · exact le_add_of_nonneg_of_le (h _) (tilt_large hn hd (by simpa using he))
  next => exact mul_nonneg ha (add_nonneg (h _) (h _))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem marginal {α : Type} [Fintype α] (p : ι → α → ℝ)
    (hp : ∀ j, ∑ b, p j b = 1) (i : ι) (g : α → ℝ) :
    ∑ a : ι → α, (∏ j, p j (a j)) * g (a i) = ∑ b, p i b * g b := by
  let f (j : ι) (b : α) := p j b * (if i = j then g b else 1)
  have hf : ∀ a : ι → α, ∏ j, f j (a j) = (∏ j, p j (a j)) * g (a i) := by
    intro a
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [← hf]
  rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [f]
  · intro j _ h
    simp [f, Ne.symm h, hp]
  · simp

def node (a : ι → Fin n → Bool) (i : ι) := mean (a i)

def weight (x : ι → ℝ) (a : ι → Fin n → Bool) := ∏ i, law (x i) (a i)

theorem weight_sum (x : ι → ℝ) (n : ℕ) :
    (∑ a : ι → Fin n → Bool, weight x a) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (b : Fin n → Bool) => law (x i) b)]
  simp [law_sum]

omit [DecidableEq ι] in
private theorem coord {x : ι → ℝ} (hx : ‖x‖ ≤ 1) (i : ι) : |x i| ≤ 1 := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx

omit [DecidableEq ι] in
theorem weight_nonneg {x : ι → ℝ} (hx : ‖x‖ ≤ 1) (a : ι → Fin n → Bool) :
    0 ≤ weight x a :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => prob_nonneg (coord hx i) _

private theorem tensor_tail {x : ι → ℝ} (hx : ‖x‖ ≤ 1) {d r : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hdr : d ≤ r) (hn : 0 < n) :
    (∑ a : ι → Fin n → Bool, if r ≤ ‖x - node a‖ then weight x a else 0) ≤
      Fintype.card ι * (2 * (1 - d ^ 2 / 36) ^ n) := by
  let g (i : ι) (b : Fin n → Bool) : ℝ := if d ≤ |x i - mean b| then 1 else 0
  calc
    _ ≤ ∑ a : ι → Fin n → Bool, ∑ i, weight x a * g i (a i) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h : ∀ i ∈ Finset.univ, 0 ≤ weight x a * g i (a i) := by
        intro i _
        exact mul_nonneg (weight_nonneg hx a) (by unfold g; split <;> simp)
      split
      next ha =>
        have he : ¬ ∀ i, ‖(x - node a) i‖ < d :=
          fun he => not_lt.mpr (hdr.trans ha) ((pi_norm_lt_iff hd).mpr he)
        obtain ⟨i, hi⟩ := not_forall.mp he
        have hi' : d ≤ |x i - mean (a i)| := by
          simpa [node, Real.norm_eq_abs] using le_of_not_gt hi
        simpa [g, hi'] using Finset.single_le_sum h (Finset.mem_univ i)
      next => exact Finset.sum_nonneg h
    _ ≤ _ := by
      rw [Finset.sum_comm, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold weight
      rw [marginal (fun j (b : Fin n → Bool) => law (x j) b) (fun _ => law_sum _ _) i (g i)]
      simpa [g, mul_ite] using scalar_tail (coord hx i) hd hd' hn

private theorem scale {q : ℝ} (hq : 0 ≤ q) (m k : ℕ)
    (h : q^k * (2*((m:ℝ)+1)) ≤ 1) (t : ℕ) :
    (m : ℝ) * (2 * q ^ (k * (t + 1))) ≤ 1 / 2 ^ t := by
  have hpow := pow_nonneg hq k
  have hm : (m : ℝ) * (2 * q ^ k) ≤ 1 := by linarith
  have hhalf : q ^ k ≤ 1 / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [pow_mul, pow_succ, ← one_pow t (M := ℝ), ← div_pow]
  calc
    _ = m * (2 * q ^ k) * (q ^ k) ^ t := by ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ t :=
      mul_le_mul hm (pow_le_pow_left₀ hpow hhalf t) (by positivity) zero_le_one
    _ = _ := one_mul _

def rate (m R : ℕ) := 36 * R^2 * (2*m+2)

/-- TB-98: quadratic dependence on the inverse chart radius. -/
theorem concentration_at {r : ℝ} {R : ℕ} (hR : 0 < R) (hr : 1/(R:ℝ) ≤ r)
    (t : ℕ) (x : ι → ℝ) (hx : ‖x‖ ≤ 1) :
    (∑ a : ι → Fin (rate (Fintype.card ι) R * (t + 1)) → Bool,
      if r ≤ ‖x - node a‖ then weight x a else 0) ≤ 1 / 2 ^ t := by
  let d := 1/(R:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hR : (1:ℝ) ≤ R)
  let q := 1-d^2/36
  have hq : 0 ≤ q := by unfold q; nlinarith
  let m := Fintype.card ι
  let k := rate m R
  have hk : 0 < k := by unfold k rate; positivity
  apply (tensor_tail hx hd hd' hr (Nat.mul_pos hk (Nat.succ_pos t))).trans
  refine scale hq m k ?_ t
  have h₁ : q^k ≤ Real.exp (-(2*((m:ℝ)+1))) := by
    have le : q ≤ Real.exp (-(d^2/36)) := by
      unfold q
      linarith [Real.add_one_le_exp (-(d^2/36))]
    apply (pow_le_pow_left₀ hq le k).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    unfold k rate d
    push_cast
    field_simp
  rw [Real.exp_neg] at h₁
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*((m:ℝ)+1))).trans
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by
    linarith [Real.add_one_le_exp (2*((m:ℝ)+1))])

/-- A common number of bits per coordinate suffices at each precision. -/
theorem concentration {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, ∀ (t : ℕ) (x : ι → ℝ), ‖x‖ ≤ 1 →
      (∑ a : ι → Fin (k * (t + 1)) → Bool,
        if r ≤ ‖x - node a‖ then weight x a else 0) ≤ 1 / 2 ^ t := by
  obtain ⟨R,hR⟩ := exists_nat_gt r⁻¹
  have pos : 0 < (R:ℝ) := (inv_pos.mpr hr).trans hR
  exact ⟨_,concentration_at (by exact_mod_cast pos : 0 < R)
    (by rw [one_div]; exact (inv_le_comm₀ pos hr).mpr hR.le)⟩

end ThreeBody.Chart.Bits
