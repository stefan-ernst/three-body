module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases

/-! TB-142 / R26. Algebraic steps in the relative jet obstruction.
Analytic continuation, the Newtonian specialization and the passage from
implicit equations to their differentiated rows are paper inputs. -/

@[expose] public section
noncomputable section
namespace ThreeBody.ImplicitGate
open Matrix

section Loops
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- In a truncated parameter ring, a function with nonzero linear part
generates the ring. Use only nilpotence and division with scalar remainder. -/
private theorem cyclic (S : Submodule k R) (ρ : R) (a : k)
    (nil : IsNilpotent (ρ - algebraMap k R a))
    (divide : ∀ x : R, ∃ (c : k) (y : R), x = algebraMap k R c + (ρ - algebraMap k R a) * y)
    (seed : (1 : R) ∈ S) (step : ∀ x ∈ S, ρ * x ∈ S) (x : R) : x ∈ S := by
  let d := ρ - algebraMap k R a
  have next : ∀ x ∈ S, d * x ∈ S := by
    intro y hy
    unfold d
    rw [sub_mul, ← Algebra.smul_def]
    exact S.sub_mem (step _ hy) (S.smul_mem a hy)
  obtain ⟨n, hn⟩ := nil
  suffices ∀ m : ℕ, ∀ x : R, ∃ y : R, x - d ^ m * y ∈ S by
    obtain ⟨y, hy⟩ := this n x
    change d ^ n = 0 at hn
    simpa [hn] using hy
  intro m
  induction m with
  | zero => exact fun z => ⟨z, by simp⟩
  | succ m ih =>
    intro z
    obtain ⟨c, w, rfl⟩ := divide z
    obtain ⟨y, hy⟩ := ih w
    refine ⟨y, ?_⟩
    have h := S.add_mem (S.smul_mem c seed) (next _ hy)
    rw [Algebra.smul_def, mul_one, mul_sub, ← mul_assoc, ← pow_succ', ← add_sub_assoc] at h
    exact h

private def upper (x : R) := !![0, x; 0, 0]
private def lower (x : R) := !![0, 0; x, 0]
private def diag (x : R) := !![x, 0; 0, -x]

/-- Opposite loop directions generate *every* trace-zero jet, not
just their reductions at the central parameter. -/
theorem loops [CharZero k] (S : Submodule k (Matrix (Fin 2) (Fin 2) R))
    (bracket : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S)
    (ρ : R) (a : k) (unit : IsUnit ρ) (nil : IsNilpotent (ρ - algebraMap k R a))
    (divide : ∀ x : R, ∃ (c : k) (y : R), x = algebraMap k R c + (ρ - algebraMap k R a) * y)
    (p : !![0, 1; 0, 0] ∈ S) (q : !![0, 0; ρ, 0] ∈ S)
    (x y z : R) : !![x, y; z, -x] ∈ S := by
  have cross (u v : R) (hu : upper u ∈ S) (hv : lower v ∈ S) : diag (u * v) ∈ S := by
    simpa [upper, lower, diag, Matrix.mul_fin_two, mul_comm] using bracket _ hu _ hv
  have h : diag ρ ∈ S := by simpa using cross 1 ρ p q
  have half (X : Matrix (Fin 2) (Fin 2) R) (hx : X + X ∈ S) : X ∈ S := by
    rw [← two_smul k X] at hx
    simpa using S.smul_mem (2 : k)⁻¹ hx
  let U : R →ₗ[k] Matrix (Fin 2) (Fin 2) R :=
    { toFun := upper
      map_add' := by intros; simp [upper]
      map_smul' := by intros; simp [upper] }
  let L : R →ₗ[k] Matrix (Fin 2) (Fin 2) R :=
    { toFun := fun t => lower (ρ * t)
      map_add' := by intros; simp [lower, mul_add]
      map_smul' := by intros; simp [lower] }
  have up : ∀ t, upper t ∈ S := by
    apply cyclic (S.comap U) ρ a nil divide p
    intro t ht
    change upper t ∈ S at ht
    apply half (upper (ρ * t))
    simpa [diag, upper, Matrix.mul_fin_two, mul_comm] using bracket _ h _ ht
  have down : ∀ t, lower t ∈ S := by
    have aux : ∀ t, lower (ρ * t) ∈ S := by
      apply cyclic (S.comap L) ρ a nil divide
      · change lower (ρ * 1) ∈ S
        rw [mul_one]
        exact q
      intro t ht
      change lower (ρ * t) ∈ S at ht
      apply half (lower (ρ * (ρ * t)))
      have eq : lower (ρ * (ρ * t)) + lower (ρ * (ρ * t)) =
          lower (ρ * t) * diag ρ - diag ρ * lower (ρ * t) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diag, lower, mul_comm]
      rw [eq]
      exact bracket _ ht _ h
    intro t
    obtain ⟨w, rfl⟩ := unit.dvd (a := t)
    exact aux w
  simpa [diag, upper, lower] using S.add_mem (cross x 1 (up x) (down 1))
    (S.add_mem (up y) (down z))
end Loops

section Specialization
open PowerSeries

/-- Deform a finite list of target monomials along a launch line.
If their constant terms are independent over the earlier germ field
`B`, every collected coefficient series over `B` must vanish, even
when its presentation specializes to a trivial relation. -/
theorem specialize {B K ι : Type*} [Field B] [Field K] [Algebra B K] [Fintype ι]
    (u : ι → PowerSeries K) (c : ι → PowerSeries B)
    (ind : LinearIndependent B fun i => constantCoeff (u i))
    (rel : ∑ i, (PowerSeries.map (algebraMap B K) (c i)) * u i = 0) :
    ∀ i, c i = 0 := by
  have vanish (n : ℕ) : ∀ i, coeff n (c i) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      apply Fintype.linearIndependent_iff.mp ind (fun i => coeff n (c i))
      have h := congrArg (coeff n) rel
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      rw [coeff_mul, Finset.sum_eq_single (n, 0)]
      · simp [coeff_map, Algebra.smul_def]
      · rintro ⟨j, l⟩ hj ne
        rw [Finset.mem_antidiagonal] at hj
        change j + l = n at hj
        have lt : j < n := by
          by_contra! hge
          exact ne (Prod.ext (by simp; omega) (by simp; omega))
        simp [coeff_map, ih j lt]
      · simp
  intro i
  ext n
  simp [vanish n i]
end Specialization

section Gates
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem product (D : Derivation k K K) (X Y : Matrix ι ι K) :
    (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- `M = u_t A(u)` and `N = δu A(u)` for a fixed equation. The
two commute and `δM = ∂t N`. Only the initial matrix can contribute
a constant correction; the coefficient derivation need not respect
the analytic function used to define that matrix. -/
theorem correction (T D : Derivation k K K) (comm : ∀ x, T (D x) = D (T x))
    (U V M N : Matrix ι ι K) (uv : U * V = 1) (vu : V * U = 1)
    (ode : U.map T = M * U) (compat : M.map D = N.map T) (mn : M * N = N * M) :
    ∃ C : Matrix ι ι K, (∀ i j, T (C i j) = 0) ∧ U.map D = N * U + U * C := by
  let C := V * (U.map D - N * U)
  have eq : U.map D = N * U + U * C := by
    simp [C, ← Matrix.mul_assoc, uv]
  refine ⟨C, ?_, eq⟩
  have h : (U.map D).map T = (U.map T).map D := by ext; exact comm _
  rw [eq, ode, Matrix.map_add _ (map_add T), product T N, product T U, product D M, compat,
    eq, ode, ← Matrix.mul_assoc N M, ← mn, Matrix.mul_add, ← Matrix.mul_assoc M U,
    Matrix.mul_assoc M N] at h
  have zero : U * C.map T = 0 := by
    rw [← add_assoc, add_assoc (N.map T * U)] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have c : C.map T = 0 := by
    simpa [← Matrix.mul_assoc, vu] using congrArg (V * ·) zero
  exact fun i j => congrArg (fun X => X i j) c

end Gates

section Implicit
open IntermediateField
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]

/-- Include the gate entries in `z`. The differentiated equations
and the argument response rows have a common invertible left side.
The base may move under the derivation. -/
theorem stable [DecidableEq ι] (B : Type) [Field B] [Algebra B K] (z : ι → K)
    (D : Derivation k K K) (J P : Matrix ι ι K) (left : P * J = 1)
    (coeff : ∀ i j, P i j ∈ adjoin B (Set.range z))
    (base : ∀ b : B, D (algebraMap B K b) ∈ adjoin B (Set.range z))
    (rows : ∀ i, (J *ᵥ (fun j => D (z j))) i ∈ adjoin B (Set.range z))
    (x : K) (hx : x ∈ adjoin B (Set.range z)) : D x ∈ adjoin B (Set.range z) := by
  let E := adjoin B (Set.range z)
  induction hx using adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    have h : (P *ᵥ (J *ᵥ (fun j => D (z j)))) i ∈ E :=
      E.sum_mem fun j _ => E.mul_mem (coeff i j) (rows j)
    simpa [mulVec_mulVec, left] using h
  | algebraMap b => exact base b
  | add x y _ _ dx dy => rw [map_add]; exact E.add_mem dx dy
  | inv x hx dx =>
    rw [D.leibniz_inv, smul_eq_mul, sq]
    exact E.mul_mem (E.neg_mem (E.mul_mem (E.inv_mem hx) (E.inv_mem hx))) dx
  | mul x y hx hy dx dy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact E.add_mem (E.mul_mem hx dy) (E.mul_mem hy dx)

open AlgebraicIndependent Cardinal

/-- No collection of mixed derivatives of one output, in any order,
can contain more independent elements than the total generator count. -/
theorem budget (B : Type) [Field B] [Algebra B K] (z : ι → K)
    (ds : Set (Derivation k K K))
    (closed : ∀ D ∈ ds, ∀ x ∈ adjoin B (Set.range z), D x ∈ adjoin B (Set.range z))
    {y : K} (output : y ∈ adjoin B (Set.range z))
    {n : ℕ} (words : Fin n → List (Derivation k K K))
    (allowed : ∀ i, ∀ D ∈ words i, D ∈ ds)
    (ind : AlgebraicIndependent B (fun i => (words i).foldl (fun x D => D x) y)) :
    n ≤ Fintype.card ι := by
  let f := fun i => (words i).foldl (fun x D => D x) y
  have iter (w : List (Derivation k K K)) (hw : ∀ D ∈ w, D ∈ ds) :
      w.foldl (fun x D => D x) y ∈ adjoin B (Set.range z) := by
    clear f ind
    induction w generalizing y with
    | nil => exact output
    | cons d w ih =>
      exact ih (closed d (hw d (by simp)) _ output) (fun D h => hw D (by simp [h]))
  have sub : Set.range f ⊆ (matroid B K).closure (Set.range z) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha, b, hb, eq⟩ := mem_adjoin_iff_div.mp (iter (words i) (allowed i))
    change (words i).foldl (fun x D => D x) y ∈ _
    rw [eq, div_eq_mul_inv]
    apply Subalgebra.mul_mem
    · exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin B (Set.range z))
    · exact IsAlgebraic.inv_iff.mpr
        (isAlgebraic_algebraMap (⟨b, hb⟩ : Algebra.adjoin B (Set.range z)))
  have hi : (matroid B K).Indep (Set.range f) := ind.to_subtype_range
  have bound := hi.cardinalMk_le_cRk_of_subset sub
  rw [Matroid.cRk_closure, mk_range_eq f ind.injective] at bound
  have h : #(Fin n) ≤ #ι :=
    bound.trans (((matroid B K).cRk_le_cardinalMk _).trans mk_range_le)
  simpa [mk_fintype] using h
end Implicit
end ThreeBody.ImplicitGate
