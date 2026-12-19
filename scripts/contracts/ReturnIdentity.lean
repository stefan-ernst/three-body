import ThreeBody.ReturnIdentity

/- R27: the quartic Hamiltonian in physical canonical units, the
matrix identity over a commutative jet ring, and one violating word
of each alternating width, including higher-order input errors. -/
noncomputable section
namespace Review.ReturnIdentity
open ThreeBody.ReturnIdentity

theorem radial {K : Type} [Field K] [CharZero K]
    (D B : Derivation ℤ K K) (x p z w : K)
    (dx : D x = p) (dp : D p = -x) (dz : D z = w) (dw : D w = -6*z)
    (bx : B x = 0) (bp : B p = -3*x^2 - 9*z^2) (bz : B z = 0) (bw : B w = -18*x*z) :
    let S := 69*x^2*p + 46*p^3 + 297*p*z^2 + 54*x*z*w + 54*p*w^2
    let U := 1104*(x*p^3 - x^3*p) + 19134*z^3*w + 2259*z*w^3 +
      16*(-720*x*p*z^2 + 90*x*p*w^2 - 3*x^2*z*w + 33*p^2*z*w)
    D S / 69 = -x^3 - 9*x*z^2 ∧
      3*x^4/2 + 18*x^2*z^2 - 189*z^4/4 + B S / 138 - D U / 2944 =
        (let X := (x^2+p^2)/2; let Y := (6*z^2+w^2)/2;
         -(3*X^2/2 + 123*X*Y/46 + 2259*Y^2/736)) :=
  normal D B x p z w dx dp dz dw bx bp bz bw

theorem gate {R : Type} [CommRing R] (d r : ℕ) (large : d*d < r)
    (f : (Fin r → Matrix (Fin d) (Fin d) R) →ₘₗ[R] Matrix (Fin d) (Fin d) R)
    (u : Fin r → Matrix (Fin d) (Fin d) R) :
    ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • f (u ∘ π) = 0 :=
  matrix large f u

private def lead {V : Type} [AddCommGroup V] (e : V) (tail : AddSubgroup V) :
    AddSubgroup (ℤ × V) where
  carrier := {x | x.2 - x.1 • e ∈ tail}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 + y.2 - (x.1 + y.1) • e ∈ tail
    rw [add_zsmul, add_sub_add_comm]
    exact tail.add_mem hx hy
  neg_mem' := by
    intro x hx
    change -x.2 - (-x.1) • e ∈ tail
    rw [neg_zsmul, ← neg_sub']
    exact tail.neg_mem hx

def index {r : ℕ} (i : Fin r) := i.val + 1

/-- The same word works at any scale and for any representatives
having the indicated first terms. Only its actual inputs are required. -/
theorem sectionTest (r : ℕ) :
    ∃ p : List (Fin r × List ℕ), p.map Prod.fst = List.finRange r ∧
      (∀ s ∈ p, ∀ n ∈ s.2, 0 < n) ∧
      ∀ (V : Type) [AddCommGroup V] (op : V → V → V) (e v : ℕ → V)
        (tail : ℕ → AddSubgroup V),
        (∀ i j (c : ℤ) u, v i - e i ∈ tail i → u - c • e j ∈ tail j →
          op (v i) u - (((j : ℤ) - i) * c) • e (j+i) ∈ tail (j+i)) →
        v (r+1) - e (r+1) ∈ tail (r+1) →
        (∀ i : Fin r, v (index i) - e (index i) ∈ tail (index i)) →
        (∀ s ∈ p, ∀ n ∈ s.2, v n - e n ∈ tail n) →
        (∀ c : ℤ, let k := r+1+(p.flatMap fun s => index s.1 :: s.2).sum;
          c • e k ∈ tail k → c = 0) →
        (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
          (p.flatMap fun s => index (π s.1) :: s.2).foldl
            (fun x i => op (v i) x) (v (r+1))) ≠ 0 := by
  obtain ⟨p, hp, good, same, nz⟩ := separate (index (r := r))
    (fun i j h => Fin.ext (Nat.add_right_cancel h)) (r+1) (by omega)
    (fun i => Nat.succ_lt_succ i.isLt)
  refine ⟨p, hp, good, ?_⟩
  intro V _ op e v tail step last slots fixed nonzero
  have first (i : ℕ) : (1,v i) ∈ lead (e i) (tail i) ↔ v i - e i ∈ tail i := by
    change v i - (1 : ℤ) • e i ∈ tail i ↔ _
    rw [one_smul]
  apply detected index (r+1) p same nz (fun i => lead (e i) (tail i)) op v
  · exact fun i j c u hi hu => step i j c u ((first i).mp hi) hu
  · exact (first _).mpr last
  · exact fun i => (first _).mpr (slots i)
  · exact fun s hs i hi => (first _).mpr (fixed s hs i hi)
  · intro c hc
    let k := r+1+(word index p).sum
    change (0 : V) - c • e k ∈ tail k at hc
    rw [zero_sub, neg_mem_iff] at hc
    exact nonzero c hc

theorem copies {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Submodule K V) (c : ℕ)
    (size : Module.finrank K V ≤ Module.finrank K S + c)
    (U : ℕ → Submodule K V) (desc : ∀ i, U (i+1) ≤ U i)
    (e : ℕ → I → V) (inputs : ∀ j ≤ c, ∀ i, e j i ∈ U j) :
    ∃ j ≤ c, ∀ i, ∃ y ∈ S, e j i - y ∈ U (j+1) := by
  obtain ⟨j, hj, h⟩ := survivesLoss S c (by
    have := S.finrank_quotient_add_finrank
    omega) U desc
  exact ⟨j, hj, fun i => h _ (inputs j hj i)⟩

end Review.ReturnIdentity
