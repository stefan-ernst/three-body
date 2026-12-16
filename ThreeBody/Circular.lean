module

public import ThreeBody.Equilateral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An explicit family of global Newtonian solutions. The masses stay fixed.
The edge length R, and hence the physical frequency, can vary between orbits. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Circular

def freq (m : Body → ℝ) (R : ℝ) := Real.sqrt (totalMass m / R^3)

-- Start from a unit equilateral triangle, subtracting its mass center.
def X : Body → ℝ := ![0, 1, 1/2]
def Y : Body → ℝ := ![0, 0, Real.sqrt 3 / 2]
def center (m u : Body → ℝ) (i : Body) :=
  u i - (∑ j, m j * u j) / totalMass m

def a (m : Body → ℝ) (i : Body) : V3 := ![center m X i, center m Y i, 0]
def b (m : Body → ℝ) (i : Body) : V3 := ![-center m Y i, center m X i, 0]

def position (m : Body → ℝ) (R : ℝ) : Path 3 := fun t i k =>
  R * (a m i k * Real.cos (freq m R * t) + b m i k * Real.sin (freq m R * t))

def velocity (m : Body → ℝ) (R : ℝ) : Path 3 := fun t i k =>
  R * freq m R * (b m i k * Real.cos (freq m R * t) - a m i k * Real.sin (freq m R * t))

variable {m : Body → ℝ} {R : ℝ}

theorem mass_pos (hm : ∀ i, 0 < m i) : 0 < totalMass m :=
  add_pos (add_pos (hm 0) (hm 1)) (hm 2)

theorem freq_sq (hm : ∀ i, 0 < m i) (hR : 0 < R) :
    freq m R ^ 2 = totalMass m / R^3 :=
  Real.sq_sqrt (div_pos (mass_pos hm) (pow_pos hR _)).le

theorem centered (hm : ∀ i, 0 < m i) (u : Body → ℝ) :
    ∑ i, m i * center m u i = 0 := by
  simp only [center, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ i, m i = totalMass m by simp [totalMass, Fin.sum_univ_three],
      mul_div_cancel₀ _ (mass_pos hm).ne', sub_self]

-- Both basis triangles are centered; any common rotation and dilation is too.
theorem centered_pair (hm : ∀ i, 0 < m i) (k : Fin 3) (u v : ℝ) :
    ∑ i, m i * (a m i k * u + b m i k * v) = 0 := by
  have ha : ∑ i, m i * a m i k = 0 := by
    fin_cases k <;> simp [a, centered hm]
  have hb : ∑ i, m i * b m i k = 0 := by
    fin_cases k <;> simp [b, Finset.sum_neg_distrib, centered hm]
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    ha, hb, zero_mul, add_zero]

theorem mass_center (hm : ∀ i, 0 < m i) (R t : ℝ) (k : Fin 3) :
    ∑ i, m i * position m R t i k = 0 := by
  simp only [position, mul_left_comm (m _) R, ← Finset.mul_sum, centered_pair hm, mul_zero]

theorem unit_edges {i j : Body} (hij : i ≠ j) :
    (X j - X i)^2 + (Y j - Y i)^2 = 1 := by
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [X, Y]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem edge (m : Body → ℝ) (hR : 0 < R) (t : ℝ) {i j : Body} (hij : i ≠ j) :
    separation (position m R t i) (position m R t j) = R := by
  apply (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR.le).2
  calc
    _ = R^2 * ((X j - X i)^2 + (Y j - Y i)^2) *
        (Real.cos (freq m R * t)^2 + Real.sin (freq m R * t)^2) := by
      simp [position, a, b, center, Fin.sum_univ_three, -Real.cos_sq_add_sin_sq]
      ring
    _ = _ := by rw [unit_edges hij, Real.cos_sq_add_sin_sq, mul_one, mul_one]

theorem gravity_of_edges {p : Triple}
    (hc : ∀ k, ∑ i, m i * p i k = 0)
    (he : ∀ i j, i ≠ j → separation (p i) (p j) = R) (i : Body) (k : Fin 3) :
    accel m p i k = -(totalMass m / R^3) * p i k := by
  calc
    _ = ∑ j, m j * (p j k - p i k) / R^3 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · simp [h]
      · simp [h, he i j h]
    _ = _ := by
      simp only [div_eq_mul_inv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hc]
      rw [show ∑ j, m j = totalMass m by simp [totalMass, Fin.sum_univ_three]]
      ring

theorem gravity (hm : ∀ i, 0 < m i) (hR : 0 < R) (t : ℝ) (i : Body) (k : Fin 3) :
    accel m (position m R t) i k = -(freq m R ^ 2) * position m R t i k := by
  rw [freq_sq hm hR]
  exact gravity_of_edges (mass_center hm R t) (fun _ _ h => edge m hR t h) i k

theorem solves (hm : ∀ i, 0 < m i) (hR : 0 < R) :
    Solves m Set.univ (position m R) (velocity m R) where
  positive := hm
  apart t _ i j hij := by rw [edge m hR t hij]; exact hR
  velocity t _ i k := by
    have d := (hasDerivAt_id' t).const_mul (freq m R)
    apply (((d.cos.const_mul (a m i k)).fun_add
      (d.sin.const_mul (b m i k))).const_mul R).congr_deriv
    unfold velocity
    ring
  gravity t _ i k := by
    have d := (hasDerivAt_id' t).const_mul (freq m R)
    apply (((d.cos.const_mul (b m i k)).fun_sub
      (d.sin.const_mul (a m i k))).const_mul (R * freq m R)).congr_deriv
    rw [gravity hm hR]
    unfold position
    ring

theorem edge_x (m : Body → ℝ) (R t : ℝ) :
    position m R t 1 0 - position m R t 0 0 = R * Real.cos (freq m R * t) := by
  simp [position, a, b, center, X, Y]
  ring

end ThreeBody.Circular
