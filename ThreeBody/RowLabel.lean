module

public import ThreeBody.MatchedRates
public import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-157. Decode a dyadic line from perturbed windows and rounded
real scores. The endpoint and filtering guarantees are paper inputs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.RowLabel
open MatchedRates
open scoped ComplexConjugate

/-- The `i`th step queries the sign at the already decoded low bits. -/
def decode (score : ℕ → ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let u := decode score i
    if score i u < 0 then u + 2^i else u

theorem cancel (j m : ℕ) (hm : 0 < m) :
    phase (j / ((m:ℝ)*2)) * phase (-(↑(j%m):ℝ) / (m*2)) =
      if j/m%2 = 0 then 1 else -1 := by
  have eq : (j:ℝ) = ↑(j%m) + (m:ℝ) * ((↑(j/m%2):ℝ) + 2 * ↑(j/m/2)) := by
    exact_mod_cast (show j = j%m + m * (j/m%2 + 2*(j/m/2)) by
      rw [Nat.mod_add_div, Nat.mod_add_div])
  rw [← phase_mul, show (j:ℝ)/(m*2) + -(↑(j%m):ℝ)/(m*2) =
      (↑(j/m%2):ℝ)/2 + ↑(j/m/2) by field_simp; linarith, phase_mul]
  have one : phase (↑(j/m/2)) = 1 := by
    generalize j/m/2 = q
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I q using 2
    push_cast
    ring
  rw [one, mul_one]
  have h := Nat.mod_lt (j/m) (by decide : 0 < 2)
  split
  · simp [phase, show j/m%2 = 0 by omega]
  · rw [show j/m%2 = 1 by omega, Nat.cast_one]
    unfold phase
    rw [show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I]

theorem product {a b z : ℂ} (ha : ‖a-z‖ ≤ ‖z‖/8) (hb : ‖b-z‖ ≤ ‖z‖/8) :
    |(a * conj b).re - ‖z‖^2| ≤ 17/64 * ‖z‖^2 := by
  have size : ‖b‖ ≤ 9/8 * ‖z‖ := by linarith [norm_sub_norm_le b z]
  have eq : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← eq, ← Complex.sub_re, eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show a * conj b - z * conj z = (a-z) * conj b + z * conj (b-z) by
    rw [map_sub]; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  nlinarith [mul_le_mul ha size (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left hb (norm_nonneg z)]

theorem rotate {w b z r t : ℂ} (hw : ‖w-z*t‖ ≤ ‖z‖/8) (ht : ‖t‖ = 1)
    (hb : ‖b-z‖ ≤ ‖z‖/8) {s : ℂ} (hs : ‖s-r‖ ≤ 1/16) :
    |(w * s * conj b).re - (w * r * conj b).re| ≤ ‖z‖^2/8 := by
  have bw : ‖w‖ ≤ 9/8 * ‖z‖ := by
    have h := norm_sub_norm_le w (z*t)
    rw [norm_mul, ht, mul_one] at h
    linarith
  have bb : ‖b‖ ≤ 9/8 * ‖z‖ := by linarith [norm_sub_norm_le b z]
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
  refine (mul_le_mul (mul_le_mul bw hs (norm_nonneg _) (by positivity)) bb
    (norm_nonneg _) (by positivity)).trans ?_
  nlinarith [sq_nonneg ‖z‖]

/-- The estimate only needs to hold on the correct prefix. No phase
or amplitude of `z` is supplied to `decode`. -/
theorem recover (score : ℕ → ℕ → ℝ) (j N : ℕ) (z b : ℂ) (w : ℕ → ℂ)
    (hz : 0 < ‖z‖) (hb : ‖b-z‖ ≤ ‖z‖/8)
    (hw : ∀ i < N, ‖w i - z * phase (j / ((↑(2^i:ℕ):ℝ)*2))‖ ≤ ‖z‖/8)
    (hs : ∀ i < N, ∀ u < 2^i,
      |score i u - (w i * phase (-(u:ℝ) / ((↑(2^i:ℕ):ℝ)*2)) * conj b).re| ≤ ‖z‖^2/8) :
    decode score N = j % 2^N := by
  induction N with
  | zero => simp [decode, Nat.mod_one]
  | succ i ih =>
    rw [decode, ih (fun k hk => hw k (by omega)) (fun k hk => hs k (by omega)),
      Nat.mod_pow_succ]
    let m := 2^i
    have hm : 0 < m := by unfold m; positivity
    let r := phase (-(↑(j%m):ℝ) / ((m:ℝ)*2))
    have hr : ‖r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have e := hw i (by omega)
    have h : ‖(w i - z * phase (j / ((m:ℝ)*2))) * r‖ ≤ ‖z‖/8 := by
      rw [norm_mul, hr, mul_one]; exact e
    rw [sub_mul, mul_assoc, show phase (j / ((m:ℝ)*2)) * r = _ from cancel j m hm] at h
    have s := abs_le.mp (hs i (by omega) (j%m) (Nat.mod_lt _ hm))
    change -_ ≤ score i (j%m) - (w i * r * conj b).re ∧ _ ≤ _ at s
    change (if score i (j%m) < 0 then j%m + m else j%m) = j%m + m*(j/m%2)
    have pos : 0 < ‖z‖^2 := by positivity
    split at h
    · rw [mul_one] at h
      have p := abs_le.mp (product h hb)
      rw [ite_eq_right (by linarith : ¬ score i (j%m) < 0), show j/m%2 = 0 by assumption]
      simp
    · rw [mul_neg_one, sub_neg_eq_add] at h
      have neg : ‖-(w i * r)-z‖ ≤ ‖z‖/8 := by rw [← neg_add', norm_neg]; exact h
      have p := abs_le.mp (product neg hb)
      rw [neg_mul, Complex.neg_re] at p
      have bit : j/m%2 = 1 := by have := Nat.mod_lt (j/m) (by decide : 0 < 2); omega
      rw [ite_eq_left (by linarith : score i (j%m) < 0), bit, mul_one]

/-- Undo the last scaling in mesh units. `y` allows a further eight
mesh units of absolute arithmetic error. -/
theorem tag (k : ℤ) (x scale inv y : ℝ) (undo : inv * scale = 1)
    (size : |inv| ≤ 4) (fine : |x - scale*(32*k)| ≤ 1)
    (arith : |y - inv*x| ≤ 8) : round (y/32) = k := by
  have e := mul_le_mul size fine (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_sub, ← mul_assoc, undo, one_mul] at e
  rw [round_eq_iff]
  constructor <;> linarith [abs_le.mp e, abs_le.mp arith]

theorem depth (k : ℤ) (B : ℕ) (odd : Odd k) : ((k:ℚ) / 2^B).den = 2^B := by
  have h := Rat.den_div_eq_of_coprime (a := k) (b := ↑(2^B : ℕ)) (by positivity)
    (by rw [Int.natAbs_natCast]; exact (Nat.coprime_two_right.mpr odd.natAbs).pow_right B)
  exact_mod_cast h

/-- Error relative to the *original* normalized center, in mesh units. -/
theorem displacement {x y k scale : ℝ} (snap : |x-k| ≤ 16) (size : |scale| ≤ 2)
    (fine : |y-scale*k| ≤ 1) : |y-scale*x| ≤ 33 := by
  have h := mul_le_mul size snap (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_sub] at h
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp fine, abs_le.mp h])

end ThreeBody.RowLabel
