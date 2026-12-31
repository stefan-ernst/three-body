module

public import ThreeBody.FormatGrid
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-! TB-247. One determinant before the date is chosen. The Newtonian
constants theorem and construction of a chart are paper inputs. -/
@[expose] public noncomputable section
namespace ThreeBody.GermGrid
open Finset Matrix

section Differential
variable {k E ι : Type*} [Field k] [Field E] [Algebra k E]
  (D : Derivation k E E) (constants : ∀ x, D x = 0 → ∃ a : k, algebraMap k E a = x)
include constants

/-- Normalize a nonzero coefficient. Differentiating a relation among
the first n rows leaves a relation on n-1 columns and n-1 rows. -/
theorem rows {f : ι → E} (ind : LinearIndependent k f)
    (s : Finset ι) (c : ι → E)
    (rel : ∀ j < s.card, ∑ i ∈ s, c i * D^[j] (f i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro a ha
    by_contra nz
    let b := fun i => (c a)⁻¹ * c i
    have ba : b a = 1 := inv_mul_cancel₀ nz
    have sum (j : ℕ) (hj : j < s.card) : ∑ i ∈ s, b i * D^[j] (f i) = 0 := by
      simp only [b, mul_assoc, ← Finset.mul_sum, rel j hj, mul_zero]
    have da : D (b a) = 0 := by rw [ba, D.map_one_eq_zero]
    have sub (j : ℕ) (hj : j < (s.erase a).card) :
        ∑ i ∈ s.erase a, D (b i) * D^[j] (f i) = 0 := by
      rw [card_erase_of_mem ha] at hj
      have h := congrArg D (sum j (by omega))
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_zero,
        ← Function.iterate_succ_apply', sum (j+1) (by omega)] at h
      have add := sum_erase_add (s := s) (fun i => D (b i) * D^[j] (f i)) ha
      rw [da, zero_mul, add_zero] at add
      rw [add]
      simpa [mul_comm] using h
    have db (i) (hi : i ∈ s) : D (b i) = 0 := by
      by_cases eq : i = a
      · rwa [eq]
      exact ih _ (erase_ssubset ha) _ sub i (mem_erase.mpr ⟨eq,hi⟩)
    choose! u hu using fun i hi => constants _ (db i hi)
    have h : ∑ i ∈ s, u i • f i = 0 := by
      refine (sum_congr rfl fun i hi => ?_).trans (sum 0 (card_pos.mpr ⟨a,ha⟩))
      rw [Algebra.smul_def, hu i hi]
      rfl
    have e := hu a ha
    rw [linearIndependent_iff'.mp ind s u h a ha, map_zero, ba] at e
    exact zero_ne_one e

theorem determinant [Fintype ι] [DecidableEq ι] {f : ι → E}
    (ind : LinearIndependent k f) (order : ι ≃ Fin (Fintype.card ι)) :
    (Matrix.of fun i j : ι => D^[(order i).val] (f j)).det ≠ 0 := by
  intro zero
  obtain ⟨c,nz,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  apply nz
  funext i
  refine rows D constants ind univ c ?_ i (mem_univ _)
  intro j hj
  obtain ⟨u,hu⟩ := order.surjective ⟨j,by simpa using hj⟩
  simpa [mulVec, dotProduct, hu, mul_comm] using congrFun h u

end Differential

/-- Cancel in the chart domain *before* restriction. A factor that
vanishes along the curve cannot be cancelled after restriction. -/
theorem lowest {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (restrict : R →+* S) {f a b : R} (j : ℕ) (rel : f^j * (a+f*b) = 0)
    (vanish : restrict f = 0) (detect : restrict a ≠ 0) : f = 0 := by
  by_contra ne
  have eq := (mul_eq_zero.mp rel).resolve_left (pow_ne_zero j ne)
  apply detect
  simpa [vanish] using congrArg restrict eq

open PredictionTarget

/-- The bad date, witness and tests can all depend on the address.
Only the nonzero exceptional polynomial must be common to the grid. -/
theorem select (a : Anchor) {B : ℕ} (G : Finset (Address B))
    {p : FormatGrid.Poly 12} (hp : p ≠ 0) (many : p.totalDegree * (2^B)^11 < G.card)
    {I : Type*} (test : Address B → I → Prop)
    (exception : ∀ i ∈ G, ∀ j, ¬test i j → MvPolynomial.eval (FormatGrid.row a B i) p = 0) :
    ∃ i ∈ G, ∀ j, test i j := by
  by_contra! h
  apply (not_le.mpr many)
  apply FormatGrid.zeros a B hp G
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  exact exception i hi j hj

end ThreeBody.GermGrid

namespace ThreeBody.GermPatch

/-- Only compare ranks *across* a prescribed degree enlargement.
Equal ranks at adjacent jet orders are not a stopping test. -/
theorem plateau (rank grow : ℕ → ℕ) (n d : ℕ)
    (bound : ∀ a, rank a ≤ n) :
    ∃ i ≤ n, rank (grow^[i+1] d) ≤ rank (grow^[i] d) := by
  by_contra! h
  have inc (i : ℕ) (hi : i ≤ n+1) : i ≤ rank (grow^[i] d) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (h i (by omega)))
  exact Nat.not_succ_le_self n ((inc (n+1) le_rfl).trans (bound _))

/-- `ident` means zero along the germ, `V` is a polynomial tangent
field. `normal` follows by transporting the linearized kernel. Two
different finite orders are used: across the patch and along the flow. -/
theorem tangent {P W : Type*} (deg : P → ℕ) (ident : P → Prop)
    (V : P → P) (cost order along base increase : ℕ)
    (step : ∀ p, deg (V p) ≤ deg p + increase)
    (jets : P → W → ℕ → ℝ) (transport : P → W → Prop)
    (normal : ∀ p, ident p → ∀ w i, deg p + i*cost ≤
      base + order*increase + cost*along → jets p w i = 0)
    (finite : ∀ p, deg p ≤ base + order*increase → ∀ w,
      (∀ i ≤ along, jets p w i = 0) → transport p w)
    (span : ∀ p, (∀ w, transport p w) → ident (V p))
    (p : P) (small : deg p ≤ base) (zero : ident p) :
    ∀ j ≤ order, ident (V^[j] p) := by
  have size (j : ℕ) : deg (V^[j] p) ≤ base + j*increase := by
    induction j with
    | zero => simpa using small
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      exact (step _).trans (by omega)
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have h : deg (V^[j] p) ≤ base + order*increase :=
      (size j).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    rw [Function.iterate_succ_apply']
    apply span
    intro w
    apply finite _ h w
    intro i hi
    apply normal _ (ih (by omega)) w i
    rw [Nat.mul_comm cost along]
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ hi)

end ThreeBody.GermPatch
