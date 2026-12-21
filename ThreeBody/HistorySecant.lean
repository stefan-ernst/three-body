module

public import ThreeBody.HistoryFit
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! TB-210. Axis pairs can be selected without a base row. Transfer
their fits to a secant and integrate profiles by a common finite rule.
The physical remainder estimates are separate from these statements. -/
@[expose] public noncomputable section
namespace ThreeBody.HistorySecant

theorem axis {d m : ℕ} (S : Finset (Fin (d+1) → Fin m))
    (many : m^d < S.card) (i : Fin (d+1)) :
    ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  let drop : S → Fin d → Fin m := fun x j => x.val (i.succAbove j)
  have notinj : ¬ Function.Injective drop := by
    intro inj
    have bound := Fintype.card_le_of_injective drop inj
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at bound
    exact many.not_ge bound
  unfold Function.Injective at notinj
  push Not at notinj
  obtain ⟨x,y,eq,ne⟩ := notinj
  refine ⟨x,x.property,y,y.property,?_,?_⟩
  · intro hi
    apply ne
    apply Subtype.ext
    funext j
    exact Fin.succAboveCases i hi (fun k => congrFun eq k) j
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun eq k

variable {I V : Type*} {r : ℕ}

/-- The lag profiles need not have any regularity. -/
def Fits (f : I → V → ℝ) (r : ℕ) (e : ℝ) : Prop :=
  ∃ (a : I → Fin r → ℝ) (b : Fin r → V → ℝ),
    ∀ i v, |(∑ j, a i j * b j v) - f i v| ≤ e

theorem secant {x y u : I → V → ℝ} {e δ h : ℝ} (pos : 0 < h)
    (hx : Fits x r e) (hy : Fits y r e)
    (rem : ∀ i v, |(x i v - y i v) / h - u i v| ≤ δ) :
    Fits u (r+r) (2*e/h + δ) := by
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,d,hy⟩ := hy
  refine ⟨fun i => Fin.append (a i) (c i),
    Fin.append (fun j v => b j v / h) (fun j v => -(d j v / h)), ?_⟩
  intro i v
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_neg, Finset.sum_neg_distrib,
    div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← sub_eq_add_neg, ← sub_mul]
  apply (abs_sub_le _ ((x i v - y i v) / h) _).trans
  refine add_le_add ?_ (rem i v)
  rw [← div_eq_mul_inv, ← sub_div, abs_div, abs_of_pos pos, sub_sub_sub_comm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
    rw [two_mul]; exact add_le_add (hx i v) (hy i v))) pos.le

-- Integrate from a row-dependent starting value. The same nodes and
-- weights work across rows, but can change with the requested lag.
theorem primitive {f g : I → V → ℝ} {e δ D : ℝ} (hf : Fits f r e)
    {n : ℕ} (start : I → ℝ) (node : V → Fin n → V) (w : V → Fin n → ℝ)
    (he : 0 ≤ e) (mass : ∀ v, ∑ k, |w v k| ≤ D)
    (quad : ∀ i v, |start i + (∑ k, w v k * f i (node v k)) - g i v| ≤ δ) :
    Fits g (r+1) (D*e + δ) := by
  obtain ⟨a,b,ha⟩ := hf
  refine ⟨fun i => Fin.cons (start i) (a i), Fin.cons (fun _ => 1)
    (fun j v => ∑ k, w v k * b j (node v k)), ?_⟩
  intro i v
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_one, Finset.mul_sum]
  apply (abs_sub_le _ (start i + ∑ k, w v k * f i (node v k)) _).trans
  refine add_le_add ?_ (quad i v)
  rw [add_sub_add_left_eq_sub, Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass v) he)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  simp_rw [mul_left_comm (a i _) (w v k), ← Finset.mul_sum, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha i _) (abs_nonneg _)

-- A bounded-coefficient witness need not have exact dyadic weights.
-- Track one row through a layer of its bit-addressed representation.
theorem layer (w c x y : Fin r → ℝ) {B e δ a t : ℝ}
    (fit : |(∑ j, w j * x j) - t| ≤ a)
    (size : ∀ j, |x j| ≤ B) (rounded : ∀ j, |c j-w j| ≤ δ)
    (cap : ∀ j, |c j| ≤ 1) (child : ∀ j, |y j-x j| ≤ e) :
    |(∑ j, c j * y j) - t| ≤ r * (e + δ*B) + a := by
  apply (abs_sub_le _ (∑ j, w j * x j) _).trans
  refine add_le_add ?_ fit
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  suffices H : ∀ j, |c j * y j - w j * x j| ≤ e + δ*B by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => H j)
  intro j
  rw [show c j*y j-w j*x j = c j*(y j-x j)+(c j-w j)*x j by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul (cap j) (child j) (abs_nonneg _) zero_le_one).trans
    (one_mul e).le) (mul_le_mul (rounded j) (size j) (abs_nonneg _)
    ((abs_nonneg _).trans (rounded j)))

end ThreeBody.HistorySecant
