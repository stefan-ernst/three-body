module

public import ThreeBody.SpaceSharedCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R5. Invert the physical stamp with direct queries at rational
scaled times. The upper endpoint may fall short by a fixed slack. No
height bound is needed beyond the target and no cache is assumed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.PrefixClock

open Space Space.Horizon Space.Horizon.Shared

def cut (before : ℚ → Bool) : ℕ → ℚ → ℚ → ℚ
  | 0, l, _ => l
  | n+1, l, r =>
    let m := (l+r)/2
    if before m then cut before n m r else cut before n l m

theorem cut_bound {before : ℚ → Bool} {y d : ℝ}
    (test : ∀ x : ℚ, 0 ≤ x → if before x then (x:ℝ) ≤ y else y ≤ x+d)
    (n : ℕ) {l r : ℚ} (hl : 0 ≤ l) (ho : l ≤ r)
    (lo : (l:ℝ) ≤ y) (hi : y ≤ r+d) :
    let x := (cut before n l r : ℝ)
    x ≤ y ∧ y ≤ x + ((r:ℝ)-l) * (1/2:ℝ)^n + d := by
  induction n generalizing l r with
  | zero =>
    simp only [cut, pow_zero, mul_one]
    exact ⟨lo, by linarith⟩
  | succ n ih =>
    let m := (l+r)/2
    have lm : l ≤ m := by unfold m; linarith
    have mr : m ≤ r := by unfold m; linarith
    have mid : (m:ℝ) = ((l:ℝ)+r)/2 := by simp [m]
    have h := test m (hl.trans lm)
    rw [cut]
    change (let x := ((if before m then cut before n m r else cut before n l m : ℚ) : ℝ)
            x ≤ y ∧ y ≤ x + ((r:ℝ)-l) * (1/2:ℝ)^(n+1) + d)
    split <;> rename_i hb
    · rw [ite_eq_left hb] at h
      have he : ((r:ℝ)-l) * (1/2:ℝ)^(n+1) = ((r:ℝ)-m) * (1/2:ℝ)^n := by
        rw [mid, pow_succ]; ring
      rw [he]
      exact ih (hl.trans lm) mr h hi
    · rw [ite_eq_right hb] at h
      have he : ((r:ℝ)-l) * (1/2:ℝ)^(n+1) = ((m:ℝ)-l) * (1/2:ℝ)^n := by
        rw [mid, pow_succ]; ring
      rw [he]
      exact ih hl lm lo h

/-- `A x` only needs to enclose the normalized state. A probe is
declared earlier only when its entire residual interval is negative. -/
theorem locate {M : Masses} {z : ℝ → Space.Phase} {e T b h d ε y : ℝ}
    (H : Run M e z) (hp : Protected M e z b T) (hm : Margins M e T ε b h d)
    (ht : stamp (globe M e z (width M e * y)) = T)
    (A : ℚ → Sphere)
    (ha : ∀ x : ℚ, 0 ≤ x → ‖globe M e z (width M e * x) - A x‖ ≤ d)
    {U : ℚ} (hy : 0 ≤ y) (hu : y ≤ U) (n : ℕ) :
    let x := (cut (fun t => prior false T d (A t)) n 0 U : ℝ)
    x ≤ y ∧ y ≤ x + (U:ℝ) * (1/2:ℝ)^n + h/2 := by
  have hw := width_pos M e
  have test (x : ℚ) (hx : 0 ≤ x) :
      if prior false T d (A x) then (x:ℝ) ≤ y else y ≤ (x:ℝ) + h/2 := by
    split <;> rename_i hb
    · by_contra! h
      have ho := H.globe_strict.monotone (mul_le_mul_of_nonneg_left h.le hw.le)
      rw [← ht] at hb
      have hi := prior_false (back := false) (globe_positive _ _ _ _) (ha x hx)
        (T := stamp (globe M e z (width M e * y))) (by exact ho)
      simp [hi] at hb
    · by_contra! hfar
      have hs : width M e / 2 * h ≤ width M e * y - width M e * x := by
        nlinarith
      have he := earlier_time (back := false) H ht (t := width M e * x)
        (by change 0 ≤ width M e * x; positivity)
        (by change width M e * x ≤ width M e * y; nlinarith [hm.mesh])
      have ha' := (hp _ he).1
      have hg := clock_lead (back := false) H hm.pos hm.mesh
        (hp _ (by rw [ht])).2 ht (t := width M e * x) hs
      exact hb (prior_true hm (by linarith only [ha',hm.pos]) (ha x hx) hg)
  have hu' : (0:ℚ) ≤ U := by exact_mod_cast hy.trans hu
  simpa using cut_bound test n (l := 0) le_rfl hu' (by simpa using hy)
    (by linarith [hm.mesh])

end ThreeBody.Foundation.PrefixClock
