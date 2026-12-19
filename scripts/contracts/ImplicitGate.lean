import ThreeBody.ImplicitGate

/- R26: check the Lie calculation from a nonzero linear term, the
specialization with earlier series coefficients, the correction at a
moving argument and the independent-row budget from the augmented system. -/
noncomputable section
namespace Review.ImplicitGate
open ThreeBody.ImplicitGate Matrix IntermediateField

variable {k R K B : Type} [Field k] [Field K] [Field B] [Algebra k K] [Algebra B K]

theorem twoLoops [CharZero k] [CommRing R] [Algebra k R]
    (S : Submodule k (Matrix (Fin 2) (Fin 2) R))
    (bracket : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S)
    (h r b : R) (a : k) (N : ℕ) (nil : h ^ (N+1) = 0)
    (res : ∀ x : R, ∃ (c : k) (y : R), x = algebraMap k R c + h * y)
    (trace : r = algebraMap k R a + h * b) (nr : IsUnit r) (nb : IsUnit b)
    (p : !![0, 1; 0, 0] ∈ S) (q : !![0, 0; r, 0] ∈ S)
    (x y z : R) : !![x, y; z, -x] ∈ S := by
  have d : r - algebraMap k R a = h * b := by rw [trace, add_sub_cancel_left]
  apply loops S bracket r a nr _ _ p q
  · exact ⟨N+1, by rw [d, mul_pow, nil, zero_mul]⟩
  · intro t
    obtain ⟨c, w, eq⟩ := res t
    obtain ⟨v, hv⟩ := nb.dvd (a := w)
    exact ⟨c, v, by rw [eq, hv, d, mul_assoc]⟩

theorem deformation {ι : Type} [Fintype ι] (m : ι → PowerSeries K)
    (c : ι → PowerSeries B) (nonzero : ∃ i, c i ≠ 0)
    (ind : LinearIndependent B fun i => PowerSeries.constantCoeff (m i)) :
    ∑ i, PowerSeries.map (algebraMap B K) (c i) * m i ≠ 0 := by
  obtain ⟨i, hi⟩ := nonzero
  exact fun rel => hi (specialize m c ind rel i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem argument (T D : Derivation k K K) (comm : ∀ x, T (D x) = D (T x))
    (u : K) (A A' U V : Matrix ι ι K) (uv : U * V = 1) (vu : V * U = 1)
    (ode : U.map T = (T u • A) * U)
    (atTime : ∀ i j, T (A i j) = T u * A' i j)
    (atLaunch : ∀ i j, D (A i j) = D u * A' i j) :
    ∃ C : Matrix ι ι K, (∀ i j, T (C i j) = 0) ∧ U.map D = (D u • A) * U + U * C := by
  apply correction T D comm U V (T u • A) (D u • A) uv vu ode
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz,
      atTime, atLaunch, comm]
    rw [mul_left_comm (T u)]
  · rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]

theorem finite (B : Type) [Field B] [Algebra B K] (z : ι → K)
    (ds : Set (Derivation k K K)) (J P : Matrix ι ι K) (reg : P * J = 1)
    (inv : ∀ i j, P i j ∈ adjoin B (Set.range z))
    (base : ∀ D ∈ ds, ∀ b : B, D (algebraMap B K b) ∈ adjoin B (Set.range z))
    (rows : ∀ D ∈ ds, ∀ i, (∑ j, J i j * D (z j)) ∈ adjoin B (Set.range z))
    (y : K) (output : y ∈ adjoin B (Set.range z))
    (N : ℕ) (words : Fin (3 * (N+1)) → List (Derivation k K K))
    (allowed : ∀ i, ∀ D ∈ words i, D ∈ ds)
    (ind : AlgebraicIndependent B (fun i => (words i).foldl (fun x D => D x) y)) :
    3 * (N+1) ≤ Fintype.card ι :=
  budget B z ds (fun D h => stable B z D J P reg inv (base D h) (rows D h))
    output words allowed ind

end Review.ImplicitGate
