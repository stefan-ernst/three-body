module

public import ThreeBody.ChartMass
public import ThreeBody.ChartConcentration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! TB-68. Polynomial partition of unity with exponentially small weight
outside any fixed chart radius on the signed cube. The same linear budget
controls total degree and log of the summed coefficient one-norm. -/
@[expose] public noncomputable section
namespace ThreeBody.Chart
open MvPolynomial

variable {ι : Type}

namespace Bits

private def coin (i : ι) (b : Bool) : MvPolynomial ι ℝ :=
  C (1 / 2 : ℝ) + C (sign b / 2) * X i

private theorem coin_mass (i : ι) (b : Bool) : mass (coin i b) ≤ 1 := by
  refine (mass_add _ _).trans ((add_le_add le_rfl (mass_mul _ _)).trans ?_)
  rw [mass_C, mass_C, mass_X]
  cases b <;> norm_num [sign]

private theorem coin_degree (i : ι) (b : Bool) : (coin i b).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  simp

private theorem eval_coin (x : ι → ℝ) (i : ι) (b : Bool) :
    eval x (coin i b) = prob (x i) b := by
  simp [coin, prob]
  ring

variable [Fintype ι] {n : ℕ}

private def poly (a : ι → Fin n → Bool) := ∏ i, ∏ j, coin i (a i j)

private theorem eval_poly (x : ι → ℝ) (a : ι → Fin n → Bool) :
    eval x (poly a) = weight x a := by
  simp only [poly, map_prod, eval_coin, weight, law]

private theorem poly_degree (a : ι → Fin n → Bool) :
    (poly a).totalDegree ≤ Fintype.card ι * n := by
  calc
    _ ≤ ∑ _i : ι, ∑ _j : Fin n, 1 := by
      refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun _ _ => coin_degree _ _)
    _ = _ := by simp

private theorem poly_mass (a : ι → Fin n → Bool) : mass (poly a) ≤ 1 := by
  refine (mass_prod _ _).trans (Finset.prod_le_one₀ (fun _ _ => mass_nonneg _) fun i _ => ?_)
  exact (mass_prod _ _).trans
    (Finset.prod_le_one₀ (fun _ _ => mass_nonneg _) fun _ _ => coin_mass _ _)

private theorem sum_poly_mass [DecidableEq ι] (n : ℕ) :
    (∑ a : ι → Fin n → Bool, mass (poly a)) ≤ (2 : ℝ) ^ (Fintype.card ι * n) := by
  calc
    _ ≤ ∑ _a : ι → Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun _ _ => poly_mass _
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

end Bits

def WeightBound (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) (C : ℕ) :=
    ∀ t : ℕ, ∃ (α : Type) (_ : Fintype α) (node : α → ι → ℝ)
      (w : α → MvPolynomial ι ℝ),
      (∀ a, (w a).totalDegree ≤ C * (t + 1)) ∧
      (∑ a, mass (w a)) ≤ (2 : ℝ) ^ (C * (t + 1)) ∧
      ∀ x : ι → ℝ, ‖x‖ ≤ 1 →
        (∀ a, 0 ≤ eval x (w a)) ∧ (∑ a, eval x (w a)) = 1 ∧
        (∑ a, if r ≤ ‖x - node a‖ then eval x (w a) else 0) ≤ 1 / (2 : ℝ) ^ t

theorem weights_at [Fintype ι] [DecidableEq ι] {r : ℝ} {R : ℕ} (hR : 0 < R)
    (hr : 1/(R:ℝ) ≤ r) :
    WeightBound ι r (Fintype.card ι * Bits.rate (Fintype.card ι) R) := by
  intro t
  let k := Bits.rate (Fintype.card ι) R
  refine ⟨ι → Fin (k * (t + 1)) → Bool, inferInstance, Bits.node, Bits.poly, ?_⟩
  rw [Nat.mul_assoc]
  refine ⟨Bits.poly_degree, Bits.sum_poly_mass _, fun x hx => ?_⟩
  simp only [Bits.eval_poly]
  exact ⟨Bits.weight_nonneg hx, Bits.weight_sum _ _, Bits.concentration_at hR hr t x hx⟩

/-- A single weight family works on the whole signed cube. -/
theorem weights [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : 0 < r) :
    ∃ C : ℕ, WeightBound ι r C := by
  obtain ⟨R,hR⟩ := exists_nat_gt r⁻¹
  have pos : 0 < (R:ℝ) := (inv_pos.mpr hr).trans hR
  exact ⟨_,weights_at (by exact_mod_cast pos : 0 < R)
    (by rw [one_div]; exact (inv_le_comm₀ pos hr).mpr hR.le)⟩

end ThreeBody.Chart
