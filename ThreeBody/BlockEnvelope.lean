module
public import ThreeBody.BlockPromise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Closed-form simultaneous budgets. Use s=4u, 4s fractional
bits, and reserve g bits per height on both descents and completions. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn

theorem ulp_pos (p : ℕ) : 0 < ulp p := by unfold ulp; positivity

theorem ulp_anti {a b : ℕ} (h : a ≤ b) : ulp b ≤ ulp a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem ulp_le_one (a : ℕ) : ulp a ≤ 1 := by simpa [ulp] using ulp_anti (Nat.zero_le a)

theorem dummy_scale (A p : ℕ) : (2:ℝ)^A / 2^(A+p) = ulp p := by
  rw [pow_add,ulp]
  field_simp

def envelope (u g k : ℕ) : ℝ := ((2:ℝ)^g)^k * ulp (6*u)

structure Slack (b n u g : ℕ) (J C M : ℝ) : Prop where
  spare : 2*n*g ≤ u
  growth : 0 ≤ J
  split : 0 ≤ C
  size : 0 ≤ M
  starts : 2 + J ≤ 2^g
  joins : C ≤ 2^g
  hits : 2 + b * M + b * (2 * (C+1)) ≤ 2^g

namespace Slack
variable {b n u g k : ℕ} {J C M : ℝ}

theorem mono {j k : ℕ} (h : j ≤ k) : envelope u g j ≤ envelope u g k :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h) (ulp_pos _).le

theorem base (k : ℕ) : ulp (6*u) ≤ envelope u g k := by
  simpa [envelope] using mono (u := u) (g := g) (Nat.zero_le k)

theorem step (u g k : ℕ) : envelope u g (k+1) = 2^g * envelope u g k := by
  rw [envelope,envelope,pow_succ',mul_assoc]

theorem positive (u g k : ℕ) : 0 < envelope u g k := (ulp_pos _).trans_le (base k)

variable (h : Slack b n u g J C M)
include h

theorem tube (hk : k ≤ 2*n) : envelope u g k ≤ ulp (5*u) := by
  have t := (Nat.mul_le_mul_right g hk).trans h.spare
  rw [envelope,← pow_mul,ulp,ulp,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_comm g k]; omega)

theorem joined (k : ℕ) : C * envelope u g k ≤ envelope u g (k+1) := by
  rw [step]
  exact mul_le_mul_of_nonneg_right h.joins (positive ..).le

theorem room (hk : k < n) :
    ulp (16*u) + envelope u g k + J * envelope u g (2*n-(k+1)) ≤ envelope u g (2*n-k) := by
  let j := 2*n-(k+1)
  have eq : 2*n-k = j+1 := by unfold j; omega
  have lo : ulp (16*u) ≤ envelope u g j := (ulp_anti (by omega : 6*u ≤ 16*u)).trans (base j)
  have bd : envelope u g k ≤ envelope u g j := mono (by unfold j; omega)
  rw [eq,step]
  change _ + J * envelope u g j ≤ _
  linarith [mul_le_mul_of_nonneg_right h.starts (positive u g j).le]

theorem hit (k : ℕ) :
    hitCost b (16*u) (ulp (6*u)) (C * envelope u g k) M ≤ envelope u g (k+1) := by
  let e := envelope u g k
  have lo : ulp (16*u) ≤ e := (ulp_anti (by omega : 6*u ≤ 16*u)).trans (base k)
  have bd : ulp (6*u) ≤ e := base k
  have hm := h.size
  rw [hitCost,step]
  calc
    _ ≤ e + b * (e * M) + (b * (2 * (C*e + e)) + e) := by gcongr
    _ = (2 + b * M + b * (2 * (C+1))) * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.hits (positive ..).le

end Slack
end ThreeBody.BlockLearn
