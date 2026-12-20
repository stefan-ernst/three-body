module

public import ThreeBody.MatchedRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-182. Box filters and a shifted quotient for identifying a grid
line. The nearby-torus comparison and cost of samples are paper inputs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ShortLabel
open MatchedRates Finset

theorem chord (x : ℝ) (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖phase x - 1‖ := by
  unfold phase
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have eq : 2*Real.pi*x/2 = Real.pi*x := by ring
  rw [eq]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi*x)
    (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  linarith

def box (n : ℕ) (x : ℝ) : ℂ := (∑ i ∈ range n, phase x ^ i) / (n:ℂ)

theorem attenuation (n : ℕ) (x b : ℝ) (mesh : |x| ≤ 1/2)
    (hb : 0 < b) (gap : 1 ≤ 2*b*n*|x|) : ‖box n x‖ ≤ b := by
  have hn : (0:ℝ) < n := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*b) h) (abs_nonneg x)]
  have hx : 0 < |x| := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*b*n) h]
  rw [box, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  refine (SharedCurves.leakage (z := phase x) (d := 4*|x|)
    (Complex.norm_exp_ofReal_mul_I _) (by positivity) (chord x mesh) n).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Sum the leakage over the entire retained spectrum. The complex
coefficients may include a further normalized box and a time shift. -/
theorem stop {ι : Type*} [Fintype ι] (n B : ℕ) (c : ι → ℂ) (x : ι → ℝ)
    (mesh : ∀ k, |x k| ≤ 1/2) (gap : ∀ k, 1 ≤ n*|x k|) :
    ‖∑ k, c k * box n (x k) ^ B‖ ≤ (∑ k, ‖c k‖) * (1/2:ℝ)^B := by
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro k _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (attenuation n (x k) (1/2) (mesh k) (by norm_num) (by linarith [gap k])) B) (norm_nonneg _)

theorem pass {ι : Type*} [Fintype ι] (p θ : ι → ℝ)
    (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (small : ∀ i, |θ i| ≤ 1/4) :
    ‖1 - ∑ i, (p i:ℂ) * Complex.exp (Complex.I * θ i)‖ ≤ 1/4 := by
  have eq : (1:ℂ) = ∑ i, (p i:ℂ) := by exact_mod_cast mass.symm
  rw [eq, ← sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun i => p i * (1/4)) _ ?_).trans ?_
  · intro i _
    rw [← mul_one (p i : ℂ), mul_assoc, one_mul, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn i), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left
      (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simpa using small i)) (nn i)
  · rw [← sum_mul, mass, one_mul]

/-- The observed maximum is within the safe arc, even if the
selected line is much weaker than out-of-band components. -/
theorem locate {U V z c d : ℂ} {x : ℝ} (hz : 0 < ‖z‖)
    (near : ‖z-c‖ ≤ ‖z‖/4) (atNear : ‖V-c‖ ≤ ‖z‖/8)
    (best : ‖V‖ ≤ ‖U‖) (atBest : ‖U-d‖ ≤ ‖z‖/8)
    (far : 1/8 < |x| → ‖d‖ ≤ ‖z‖/8) :
    ‖z‖/2 ≤ ‖U‖ ∧ |x| ≤ 1/8 := by
  have h : ‖z‖/2 ≤ ‖U‖ := by
    linarith [norm_sub_norm_le z c, norm_sub_norm_le c V, norm_sub_rev c V]
  refine ⟨h, ?_⟩
  by_contra! bad
  linarith [far bad, norm_sub_norm_le U d]

/-- Two copies of the same filter, with measured values U and V.
The unknown complex gain c is common and need not be computed. -/
theorem quotient {U V c : ℂ} {A ρ x : ℝ} (ha : 0 < A) (hit : A/2 ≤ ‖U‖)
    (left : ‖U-c‖ ≤ A*ρ/64) (right : ‖V-c*phase x‖ ≤ A*ρ/64) :
    ‖V/U - phase x‖ ≤ ρ/16 := by
  have hu : 0 < ‖U‖ := by linarith
  have pos : 0 ≤ ρ := by nlinarith [norm_nonneg (U-c)]
  rw [div_sub' (norm_pos_iff.mp hu), norm_div, div_le_iff₀ hu]
  rw [show V - U * phase x = (V-c*phase x) + (c-U)*phase x by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, show ‖phase x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one, norm_sub_rev c U]
  nlinarith

theorem rotated {x y ρ : ℝ} {r w : ℂ} (small : ρ ≤ 1)
    (data : ‖w - phase x‖ ≤ ρ/16) (rot : ‖r - phase (-y)‖ ≤ ρ/16) :
    ‖w*r - phase (x-y)‖ ≤ ρ := by
  have hr : ‖r‖ ≤ 2 := by
    have h := norm_sub_norm_le r (phase (-y))
    rw [show ‖phase (-y)‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at h
    linarith
  rw [sub_eq_add_neg x y, phase_mul, show w*r - phase x * phase (-y) =
    (w-phase x)*r + phase x*(r-phase (-y)) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, show ‖phase x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg (w-phase x)), norm_nonneg (w-phase x)]

theorem sign {x ρ : ℝ} {z : ℂ} (pos : 0 < ρ) (arc : |x| ≤ 1/4)
    (gap : ρ/2 ≤ |x|) (err : ‖z - phase x‖ ≤ ρ) : 0 < z.im ↔ 0 < x := by
  have e := (Complex.abs_im_le_norm _).trans err
  rw [Complex.sub_im, phase, Complex.exp_ofReal_mul_I_im] at e
  have h := abs_le.mp arc
  have eq : 2/Real.pi*(2*Real.pi*x) = 4*x := by field_simp; ring
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at gap
    have s := Real.mul_le_sin (x := 2*Real.pi*x) (by positivity) (by nlinarith [Real.pi_pos])
    constructor <;> intro <;> linarith [abs_le.mp e]
  · rw [abs_of_nonpos hx] at gap
    have s := Real.sin_le_mul (x := 2*Real.pi*x) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    constructor <;> intro <;> linarith [abs_le.mp e]

/-- `k` is the first label of the upper half. Saturate thresholds
outside the arc rather than evaluating a periodic sign there. -/
def above (w : ℂ) (r : ℕ → ℂ) (a ρ : ℝ) (k : ℕ) : Bool :=
  let y := a + ρ*((k:ℝ)-1/2)
  if y < -1/8 then true else if 1/8 < y then false else decide (0 < (w*r k).im)

def search (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    let k := lo + 2^n
    search test n (if test k then k else lo)

theorem bisect (j : ℕ) (test : ℕ → Bool) (ok : ∀ k, test k = true ↔ k ≤ j)
    (n lo : ℕ) (low : lo ≤ j) (high : j < lo + 2^n) : search test n lo = j := by
  induction n generalizing lo with
  | zero => simp only [pow_zero] at high; rw [search]; omega
  | succ n ih =>
    simp only [search, ok]
    rw [pow_succ] at high
    split <;> apply ih <;> omega

theorem recover (n j : ℕ) (bound : j < 2^n) (a ρ : ℝ) (w : ℂ) (r : ℕ → ℂ)
    (pos : 0 < ρ) (small : ρ ≤ 1) (arc : |a+ρ*j| ≤ 1/8)
    (data : ‖w - phase (a+ρ*j)‖ ≤ ρ/16)
    (rot : ∀ k : ℕ, |a+ρ*((k:ℝ)-1/2)| ≤ 1/8 →
      ‖r k - phase (-(a+ρ*((k:ℝ)-1/2)))‖ ≤ ρ/16) :
    search (above w r a ρ) n 0 = j := by
  refine bisect j _ (fun k => ?_) n 0 (Nat.zero_le _) (by simpa)
  let x := a+ρ*j
  let y := a+ρ*((k:ℝ)-1/2)
  have sep : (k ≤ j → ρ/2 ≤ x-y) ∧ (j < k → x-y ≤ -ρ/2) := by
    unfold x y
    constructor
    · intro h; nlinarith [show (k:ℝ) ≤ j by exact_mod_cast h]
    · intro h; nlinarith [show (j:ℝ)+1 ≤ k by exact_mod_cast h]
  have ax : - (1/8:ℝ) ≤ x ∧ x ≤ 1/8 := abs_le.mp arc
  unfold above
  dsimp only
  split
  · next h =>
      have hy : y < -1/8 := h
      exact ⟨fun _ => le_of_not_gt fun bad => by linarith [sep.2 bad], fun _ => rfl⟩
  split
  · next h =>
      have hy : 1/8 < y := h
      exact ⟨by simp, fun bad => by linarith [sep.1 bad]⟩
  next l u =>
    have ay : |y| ≤ 1/8 := abs_le.mpr ⟨by rw [← neg_div]; exact le_of_not_gt l, le_of_not_gt u⟩
    have wide : |x-y| ≤ 1/4 := by
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ay])
    have gap : ρ/2 ≤ |x-y| := by
      rcases le_or_gt k j with h|h
      · exact (sep.1 h).trans (le_abs_self _)
      · exact le_trans (by linarith [sep.2 h] : ρ/2 ≤ -(x-y)) (neg_le_abs _)
    rw [decide_eq_true_eq, sign pos wide gap (rotated small data (rot k ay))]
    exact ⟨fun h => le_of_not_gt fun bad => by linarith [sep.2 bad],
      fun h => by linarith [sep.1 h]⟩

/-- A uniform decoder given only a noisy trace cannot distinguish
two labels whose pointwise uncertainty intervals intersect. -/
theorem indistinguishable {ι : Type*} (f g : ι → ℝ) (ε : ℝ)
    (close : ∀ t, |f t - g t| ≤ 2*ε) (D : (ι → ℝ) → ℕ) (j : ℕ)
    (left : ∀ y, (∀ t, |y t - f t| ≤ ε) → D y = j)
    (right : ∀ y, (∀ t, |y t - g t| ≤ ε) → D y = j+1) : False := by
  let y := fun t => (f t + g t)/2
  have a := left y (fun t => abs_le.mpr (by unfold y; constructor <;> linarith [abs_le.mp (close t)]))
  have b := right y (fun t => abs_le.mpr (by unfold y; constructor <;> linarith [abs_le.mp (close t)]))
  omega

end ThreeBody.ShortLabel
