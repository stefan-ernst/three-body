import ThreeBody.ScalarGate

/- R28. Specify the bracket polynomial once, independently of both
evaluations. The last check requires a nonzero signed sum, rather
than a nonzero coefficient conditional on a bracket rule. -/
noncomputable section
namespace Review.ScalarGate
open ThreeBody.ScalarGate

theorem moving {R : Type} [CommRing R] (T : Derivation ℤ R R)
    (u v : R) (b : ℕ → R) (n : ℕ) (nil : (u-v)^(n+1) = 0)
    (chain : ∀ i ≤ n, T (b i) = T v * (((i : R)+1)*b (i+1))) :
    T (∑ i ∈ Finset.range (n+1), (u-v)^i*b i) =
      T u * ∑ i ∈ Finset.range (n+1), (u-v)^i*(((i : R)+1)*b (i+1)) :=
  transport T u v b n nil chain

open Matrix in
theorem coordinates {C K : Type} [Field C] [Field K] [Algebra C K]
    (T : Derivation C K K) (flat : ∀ x, T x = 0 → ∃ c, algebraMap C K c = x)
    (n : ℕ) (A U V : Matrix (Fin n) (Fin n) K) (left : V * U = 1) (right : U * V = 1)
    (fund : ∀ i j, T (U i j) = (A * U) i j)
    (y : Fin n → K) (sol : ∀ i, T (y i) = (A *ᵥ y) i) :
    ∃ c : Fin n → C, y = U *ᵥ (algebraMap C K ∘ c) :=
  particular T flat A U V right left (Matrix.ext fund) y (funext sol)

def test {R : Type} [CommRing R] (b : R → R → R) (a c d e y : R) :=
  let step := fun i j k l => b (b i j) (b (b k l) y) + b (b k l) (b (b i j) y)
  step a c d e - step a d c e + step a e c d

theorem jointJet {R : Type} [CommRing R] (D : Derivation ℤ R R)
    (I : Ideal R) (n : ℕ) (a b u v : R) (ha : a ∈ I) (hv : v ∈ I)
    (eu : a-u ∈ I^(n+1)) (ev : b-v ∈ I^(n+1)) :
    (a*D b - b*D a) - (u*D v - v*D u) ∈ I^(n+1) :=
  truncate D I (n+1) ha hv eu ev

theorem verticalWord {R : Type} [CommRing R] (D : Derivation ℤ R R)
    (a b c d y : R) (l : List R) :
    let op := fun u v => u*D v - v*D u
    l.foldl (fun z i => op i z) (test op a b c d y) = 0 :=
  scalarWord D a b c d y l

theorem contrast {K : Type} [Field K] [CharZero K]
    (X P : Derivation ℤ K K) (x p : K)
    (xx : X x = 1) (xp : X p = 0) (px : P x = 0) (pp : P p = 1) (r : ℕ) :
    ∃ rows : List (Fin r × List ℕ), rows.map Prod.fst = List.finRange r ∧
      (∀ u ∈ rows, ∀ i ∈ u.2, 0 < i) ∧
      ∀ t : ℕ, 0 < t →
        let s := t*(r+1)
        let k := 14*t
        let op := fun u v => X u*P v - P u*X v
        let y := test op (x^(2*s+2)) (x^(4*s+2)) (x^(2*s)*p^2)
          (x^(4*s)*p^2) (x^(2*s+1)*p)
        (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
          (rows.flatMap fun u => ((π u.1).val+1) :: u.2).foldl
            (fun z i => op (-((k : K)⁻¹)*(x^(k*i+1)*p)) z) y) ≠ 0 :=
  mixed X P x p xx xp px pp (fun i : Fin r => i.val+1)
    (fun _ _ h => Fin.ext (Nat.add_right_cancel h)) (r+1) (by omega)
    (fun i => Nat.succ_lt_succ i.isLt)

end Review.ScalarGate
