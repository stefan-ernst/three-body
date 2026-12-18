module

public import ThreeBody.BlockReference
public import ThreeBody.CellVariation
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-75. Formal graph and volume propagation on one cell. The launch
weight is fixed, while the constant term of the fundamental matrix can
already include transport through earlier cells. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.JetInv
open BlockArc BlockVolume PowerSeries Matrix

abbrev S := PowerSeries ℝ

private theorem zero_solution {f r : S} (init : constantCoeff f = 0)
    (ode : derivative f = r * f) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact (coeff_zero_eq_constantCoeff_apply f).trans init
    | succ n =>
      apply (mul_eq_zero.mp (show coeff (n+1) f * ((n:ℝ)+1) = 0 from ?_)).resolve_right
        (by positivity)
      rw [← coeff_derivative, ode, coeff_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_antidiagonal.mp hk
      rw [ih k.2 (by omega), mul_zero]

section
variable {ι : Type} [DecidableEq ι]

private theorem diff_prod (s : Finset ι) (f : ι → S) :
    derivative (∏ i ∈ s, f i) =
      ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * derivative (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.erase_insert_of_ne (show a ≠ i by rintro rfl; contradiction),
      Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2), mul_assoc]

variable [Fintype ι]

private theorem jacobi {U D : Matrix ι ι S} (d : ∀ i j, derivative (U i j) = D i j) :
    derivative U.det = ∑ j, (U.updateCol j (fun i => D i j)).det := by
  simp only [det_apply', map_sum, Derivation.leibniz, Derivation.map_intCast,
    mul_zero, add_zero, smul_eq_mul, diff_prod, d, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), updateCol_self]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [updateCol_ne (Finset.mem_erase.mp hi).1]

private theorem abel {U A : Matrix ι ι S}
    (d : ∀ i j, derivative (U i j) = (A * U) i j) :
    derivative U.det = (∑ i, A i i) * U.det := by
  have eq := jacobi (U := Uᵀ) (D := (A * U)ᵀ) (fun i j => d j i)
  rw [det_transpose] at eq
  rw [eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [transpose_apply, Matrix.mul_apply]
  simpa only [transpose_apply, smul_eq_mul, det_transpose] using
    (det_updateCol_sum Uᵀ j (A j))

omit [DecidableEq ι] in
private theorem diff_mul (U V : Matrix ι ι S) :
    (U * V).map derivative = U * V.map derivative + U.map derivative * V := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem backward {U V A : Matrix ι ι S}
    (d : ∀ i j, derivative (U i j) = (A * U) i j) (inv : U * V = 1) :
    V.map derivative + V * A = 0 := by
  have du : U.map derivative = A * U := Matrix.ext d
  have eq := diff_mul V U
  rw [mul_eq_one_comm.mp inv, du, ← Matrix.mul_assoc, ← Matrix.add_mul] at eq
  have zero : (1 : Matrix ι ι S).map derivative = 0 := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [h]
  rw [zero, add_comm] at eq
  have h := congrArg (· * V) eq.symm
  rwa [Matrix.mul_assoc, inv, Matrix.mul_one, Matrix.zero_mul] at h
end

variable {m : Body → ℝ} {h : ℝ} {z : Coord → S} {U V : Matrix Coord Coord S} {initial : Z}

private def radial (z : Coord → S) (e : Body) : S :=
  ∑ k, (pos z (right e) k - pos z (left e) k) * (vel z (right e) k - vel z (left e) k)

/-- The reciprocal graph constraint propagates coefficient by coefficient. -/
theorem graph
    (hz : ∀ l, derivative (z l) = C h * field (fun j => C (m j)) z l)
    (g : onGraph (constantCoeff ∘ z)) (e : Body) :
    z (.inr e)^2 * gaps z e = 1 := by
  have dg : derivative (gaps z e) = 2 * C h * radial z e := by
    rw [gaps, map_sum, radial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [derivative_pow, map_sub, pos, hz, field]
    ring
  have dr : derivative (z (.inr e)) = C h * (-z (.inr e)^3 * radial z e) := hz _
  apply sub_eq_zero.mp
  apply zero_solution (r := -(2 * C h * z (.inr e)^2 * radial z e))
  · simpa only [map_sub, map_mul, map_pow, map_one, gaps, map_sum, pos,
      Function.comp_apply, sub_eq_zero] using g e
  · rw [map_sub, derivative_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_pow, dg, dr]
    ring

private def jac (m : Body → ℝ) (h : ℝ) (z : Coord → S) : Matrix Coord Coord S :=
  Matrix.of fun l b => C h * Flat.directional (fun j => C (m j)) z (Pi.single b 1) l

private theorem diff_weight
    (hz : ∀ l, derivative (z l) = C h * field (fun j => C (m j)) z l) :
    derivative (weight z) = (∑ i, jac m h z i i) * weight z := by
  have fixed (i : Physical) : jac m h z (.inl i) (.inl i) = 0 := by
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;> simp [jac, Flat.directional, pos, vel]
  rw [Fintype.sum_sum_type]
  simp only [fixed, Finset.sum_const_zero, zero_add]
  rw [weight, diff_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e), derivative_pow, hz]
  simp [jac, Flat.directional, field, pos, vel]
  ring

/-- Both sides satisfy Abel's scalar equation, even off the reciprocal graph. -/
theorem volume
    (hz : ∀ l, derivative (z l) = C h * field (fun j => C (m j)) z l)
    (hu : ∀ l b, derivative (U l b) = ∑ k,
      (C h * Flat.directional (fun j => C (m j)) z (Pi.single k 1) l) * U k b)
    (init : (U.map constantCoeff).det * weight initial = weight (constantCoeff ∘ z)) :
    U.det * weight (fun i => C (initial i)) = weight z := by
  have du := abel (U := U) (A := jac m h z) hu
  have wa : weight (fun i => C (initial i)) = C (weight initial) := by
    simp only [weight, map_prod, map_pow]
  rw [wa]
  apply sub_eq_zero.mp
  apply zero_solution (r := ∑ i, jac m h z i i)
  · rw [map_sub, map_mul, RingHom.map_det, constantCoeff_C, sub_eq_zero]
    simpa only [weight, map_prod, map_pow, Function.comp_apply] using! init
  · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C,
      du, diff_weight hz]
    ring

/-- The polynomial source inverse uses the original launch, not the cell start. -/
theorem inverse (gi : onGraph initial)
    (g : ∀ e, z (.inr e)^2 * gaps z e = 1)
    (vol : U.det * weight (fun i => C (initial i)) = weight z) :
    U * (multiplier (fun i => C (initial i)) z • U.adjugate) = 1 := by
  let a := fun i => C (initial i)
  have ne : weight a ≠ 0 := by
    intro eq
    apply weight_ne gi
    simpa [a, weight] using congrArg constantCoeff eq
  have cancel : multiplier a z * weight z = weight a := by
    rw [multiplier, weight, weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← mul_pow, show a (.inr e) * z (.inr e) * gaps z e * z (.inr e) =
      a (.inr e) * (z (.inr e)^2 * gaps z e) by ring, g e, mul_one]
  have eq : multiplier a z * U.det = 1 := by
    apply mul_right_cancel₀ ne
    change U.det * weight a = weight z at vol
    rw [mul_assoc, vol, one_mul, cancel]
  change U * (multiplier a z • U.adjugate) = 1
  rw [Matrix.mul_smul, mul_adjugate, smul_smul, eq, one_smul]

/-- Differentiating the inverse identity gives backward transport on the cell. -/
theorem transport
    (hu : ∀ l b, derivative (U l b) = ∑ k,
      (C h * Flat.directional (fun j => C (m j)) z (Pi.single k 1) l) * U k b)
    (inv : U * V = 1) (l b : Coord) :
    derivative (V l b) + ∑ k, V l k *
      (C h * Flat.directional (fun j => C (m j)) z (Pi.single b 1) k) = 0 := by
  have eq := backward (A := jac m h z) (U := U) hu inv
  exact congrArg (fun M => M l b) eq

end ThreeBody.BlockLearn.JetInv
