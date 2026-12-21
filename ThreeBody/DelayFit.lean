module

public import ThreeBody.ShiftWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-210. Fit a translate of one record on the initial window,
then use symmetry of time sums to extend the estimate. -/
@[expose] public noncomputable section
namespace ThreeBody.DelayFit

variable {r : ℕ} {B e δ : ℝ}

def mix (a : Fin r → ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i, a i * f (i.val+t)

private theorem weighted {a x y : Fin r → ℝ} (he : 0 ≤ e)
    (cap : ∑ i, |a i| ≤ B) (err : ∀ i, |x i-y i| ≤ e) :
    |(∑ i, a i * x i) - ∑ i, a i * y i| ≤ B*e := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right cap he)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (err i) (abs_nonneg _)

-- a is fitted; b is an unknown witness for the lag t. It need only
-- work at the early indices and at n, not on a rectangular extension.
theorem transfer (f : ℕ → ℝ) (n t : ℕ) (a b : Fin r → ℝ)
    (he : 0 ≤ e) (hd : 0 ≤ δ)
    (ca : ∑ i, |a i| ≤ B) (cb : ∑ i, |b i| ≤ B)
    (prefixFit : ∀ i : Fin r, |mix a f i - f (n+i.val)| ≤ e)
    (rows : ∀ i : Fin r, |mix b f i - f (i.val+t)| ≤ δ)
    (last : |mix b f n - f (n+t)| ≤ δ) :
    |mix a f t - f (n+t)| ≤ B*e + (B+1)*δ := by
  let u := ∑ i, a i * mix b f i
  have swap : u = ∑ j, b j * mix a f j := by
    unfold u mix
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [Nat.add_comm j.val i.val]; ring
  have one : |u - mix a f t| ≤ B*δ := weighted hd ca rows
  have two : |u - mix b f n| ≤ B*e := by
    rw [swap]
    apply weighted he cb
    intro i
    simpa only [Nat.add_comm n i.val] using prefixFit i
  rw [abs_sub_comm] at one
  linarith [abs_sub_le (mix a f t) u (f (n+t)), abs_sub_le u (mix b f n) (f (n+t))]

-- A double use of the same coefficients predicts 2n+t.
theorem twice (f g : ℕ → ℝ) (n t : ℕ) (a : Fin r → ℝ)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (cap : ∑ i, |a i| ≤ B)
    (outer : |mix a f (n+t) - f (n+(n+t))| ≤ e)
    (inner : ∀ i : Fin r, |mix a f (i.val+t) - f (n+(i.val+t))| ≤ e)
    (seed : ∀ i j : Fin r, |g (j.val+(i.val+t)) - f (j.val+(i.val+t))| ≤ δ) :
    |(∑ i, a i * mix a g (i.val+t)) - f (2*n+t)| ≤ (B+1)*e + B^2*δ := by
  have hb : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans cap
  have localFit (i : Fin r) : |mix a g (i.val+t) - f (i.val+(n+t))| ≤ B*δ+e := by
    apply (abs_sub_le _ (mix a f (i.val+t)) _).trans
    rw [Nat.add_left_comm i.val n t]
    exact add_le_add (weighted hd cap (seed i)) (inner i)
  rw [two_mul, Nat.add_assoc]
  apply (abs_sub_le _ (mix a f (n+t)) _).trans
  exact (add_le_add (weighted (add_nonneg (mul_nonneg hb hd) he) cap localFit) outer).trans
    (by apply le_of_eq; ring)

-- One refit from noisy data. The LP comparison only needs to be
-- made against the unknown translate witness at the current index.
theorem refit (f g : ℕ → ℝ) (z : Fin r → ℝ) (n : ℕ) (a w : Fin r → ℝ)
    (hb : 1 ≤ B) (hd : 0 ≤ δ) (small : δ ≤ e)
    (ca : ∑ i, |a i| ≤ B) (cw : ∑ i, |w i| ≤ B)
    (seed : ∀ i j : Fin r, |g (j.val+i.val) - f (j.val+i.val)| ≤ δ)
    (old : ∀ i : Fin r, |z i - f (n+i.val)| ≤ e)
    (witness : ∀ i : Fin r, |mix w f i - f (n+i.val)| ≤ δ)
    (lp : ∀ l : ℝ, (∀ i : Fin r, |mix w g i - z i| ≤ l) →
      ∀ i : Fin r, |mix a g i - z i| ≤ l) :
    ∀ i : Fin r, |mix a f i - f (n+i.val)| ≤ 5*B*e := by
  have test (i : Fin r) : |mix w g i - z i| ≤ B*δ + (δ+e) := by
    apply (abs_sub_le _ (mix w f i) _).trans
    refine add_le_add (weighted hd cw (seed i)) ?_
    apply (abs_sub_le _ (f (n+i.val)) _).trans
    rw [abs_sub_comm (f (n+i.val))]
    exact add_le_add (witness i) (old i)
  intro i
  have h : |mix a g i - mix a f i| ≤ B*δ := weighted hd ca (seed i)
  rw [abs_sub_comm] at h
  have tot := (abs_sub_le _ _ _).trans (add_le_add h
    ((abs_sub_le _ _ _).trans (add_le_add (lp _ test i) (old i))))
  exact tot.trans (by nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_right hb (hd.trans small)])

-- Identical observed windows must produce the same prediction at
-- any later offset, even if the rule is nonlinear.
theorem fork (f : ℕ → ℝ) (u v d : ℕ) (predict : (Fin r → ℝ) → ℝ)
    (same : ∀ i : Fin r, f (u+i.val) = f (v+i.val))
    (left : |predict (fun i => f (u+i.val)) - f (u+d)| ≤ e)
    (right : |predict (fun i => f (v+i.val)) - f (v+d)| ≤ e) :
    |f (u+d)-f (v+d)| ≤ 2*e := by
  rw [show (fun i : Fin r => f (u+i.val)) = (fun i => f (v+i.val)) from funext same,
    abs_sub_comm] at left
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add left right)

end ThreeBody.DelayFit
