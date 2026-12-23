module

public import ThreeBody.SignRegions
public import ThreeBody.EncounterBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-237. What can common delays read from different starts of one arc? -/
@[expose] public noncomputable section
namespace ThreeBody.DelayTransport
open MvPolynomial EncounterBlock EncounterWord

-- A chart need not be injective, continuous, or available to the predictor.
theorem capacity {r d : ℕ} (start : (Fin r → Bool) → ℝ) (lag : Fin r → ℝ)
    (D : ℝ → ℝ) (level ε : ℝ)
    (margin : ∀ w j, if w j then level + ε < D (start w + lag j)
                     else D (start w + lag j) < level - ε)
    (x : (Fin r → Bool) → Fin d → ℝ) (p : Fin r → MvPolynomial (Fin d) ℝ)
    (fit : ∀ w j, |eval (x w) (p j) - D (start w + lag j)| ≤ ε) :
    2^r ≤ (3 + 2 * ∑ j, (p j).totalDegree)^d := by
  let q := fun j => p j - C level
  have sign (w : Fin r → Bool) (j : Fin r) :
      0 ≤ eval (x w) (q j) ↔ w j = true := by
    simp only [q, map_sub, eval_C, sub_nonneg]
    have m := margin w j
    obtain ⟨l,h⟩ := abs_le.mp (fit w j)
    cases b : w j <;> simp [b] at m ⊢ <;> linarith
  have bound := SignCount.weak_bound q x (by
    intro a b eq
    funext j
    have e := eq j
    rw [sign,sign] at e
    exact Bool.eq_iff_iff.mpr e)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin] at bound
  apply bound.trans
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun j _ => (totalDegree_sub ..).trans (by simp)

-- Normalize grid position in units of one zeta, with zero at the bit cut.
-- The fourth and first labels may come from unrelated adjacent bits.
theorem window {a b left right period n : ℝ}
    (ha : a ≤ 3/4) (hb : b ≤ 3/4)
    (hl : |left - (a-1)| ≤ 1/64) (hr : |right - (1-b)| ≤ 1/64)
    (wide : 32 ≤ period) (rounding : |n| ≤ period/16) :
    period * left + 1 < n ∧ n < period * right - 1 := by
  have l : left ≤ -(15/64) := by linarith [(abs_le.mp hl).2]
  have h : 15/64 ≤ right := by linarith [(abs_le.mp hr).1]
  have pos : 0 ≤ period := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left l pos,(abs_le.mp rounding).1]
  · linarith [mul_le_mul_of_nonneg_left h pos,(abs_le.mp rounding).2]

-- Residual phase after removing an integer number of reference turns.
theorem drift (rate base t step turns e f : ℝ) (n : ℕ)
    (speed : |rate-base| ≤ e) (clock : |base*step-turns| ≤ f) :
    |rate*(t+n*step) - rate*t - n*turns| ≤
      n * (e * |step| + f) := by
  rw [show rate*(t+n*step) - rate*t - n*turns =
        n*((rate-base)*step+(base*step-turns)) by ring, abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right speed (abs_nonneg _)) clock

-- A single outgoing distance threshold, including a signed perturbation
-- of the entire observation. The f coefficient is the R29-H normalization.
theorem readout {t B S z : ℝ} (ht : 1 < t) (top : t < 11/10) (pos : 0 < S)
    (k : ℕ) (v : Bool)
    (err : |z - (B - S * (1 + contrast t (mul (EncounterWord.code v) (lower k)) /
        (t+1)))| ≤ S/256) :
    let mid := B - S * (1 + (contrast t (lower k) + 1/12)/(t+1))
    if v then z < mid - S/32 else mid + S/32 < z := by
  have delta : contrast t (mul (EncounterWord.code v) (lower k)) =
      contrast t (lower k) + if v then (1+t*k/6)/6 else 0 := by
    cases v <;> simp [contrast,lower,EncounterWord.code,mul,one,gen]
    ring
  rw [delta] at err
  have hp : 0 < t+1 := by linarith
  have gap : 1/27 < (1/12)/(t+1) := by rw [lt_div_iff₀ hp]; linarith
  have g := mul_lt_mul_of_pos_left gap pos
  have big : 1/12 + 1/12 ≤ (1+t*k/6)/6 := by
    linarith [mul_nonneg (show 0 ≤ t by linarith) (Nat.cast_nonneg (α := ℝ) k)]
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right big hp.le) pos.le
  simp only [add_div] at h
  obtain ⟨l,u⟩ := abs_le.mp err
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,add_zero,add_div] at l u ⊢
  · linarith
  · linarith

-- Uniform translation of the dates can implement a permutation of the words.
-- A single changed coordinate suffices; the input is still recoverable.
def flip {α : Type} (f : α → Bool) (w : α × Bool) : α × Bool :=
  (w.1, xor w.2 (f w.1))

theorem transport {α : Type} (f : α → Bool) :
    Function.Involutive (flip f) ∧ ∀ w, xor w.2 (flip f w).2 = f w.1 := by
  constructor
  · rintro ⟨a,b⟩
    cases b <;> cases h : f a <;> simp [flip,h]
  · rintro ⟨a,b⟩
    cases b <;> cases h : f a <;> simp [flip,h]

-- The answer after any list of input changes can be computed from
-- the origin and single changes there, with no other observations.
theorem reuse {α ι : Type} (G : α → Bool) (step : α → ι → α) (o : α)
    (same : ∀ x i, xor (G x) (G (step x i)) = xor (G o) (G (step o i)))
    (l : List ι) (x : α) :
    G (l.foldl step x) =
      l.foldl (fun b i => xor b (xor (G o) (G (step o i)))) (G x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih]
    rw [← same x i, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end ThreeBody.DelayTransport
