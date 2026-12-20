module

public import ThreeBody.ReturnIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-145 / R28. Back-transport of a scalar solution jet and a common
terminal for the alternating words of R27. The scalar identity is
checked before truncation, where the vertical derivative exists. -/

@[expose] public section
namespace ThreeBody.ScalarGate

variable {K : Type*} [CommRing K]

/-- Normalized solution coefficients `b i` at a moving source `v`
satisfy the chain rule in `jet`. Evaluate at displacement `u-v`.
The missing boundary term is the derivative of a vanishing power. -/
theorem transport (T : Derivation ℤ K K) (u v : K) (b : ℕ → K) (n : ℕ)
    (nil : (u-v)^(n+1) = 0)
    (jet : ∀ i ≤ n, T (b i) = T v * (((i : K)+1) * b (i+1))) :
    T (∑ i ∈ Finset.range (n+1), (u-v)^i * b i) =
      T u * ∑ i ∈ Finset.range (n+1), (u-v)^i * (((i : K)+1) * b (i+1)) := by
  let d := u-v
  let c := fun i : ℕ => d^i * (((i : K)+1) * b (i+1))
  have move (i : ℕ) : b (i+1) * T (d^(i+1)) = T d * c i := by
    simp only [c, T.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring
  have top : T d * c n = 0 := by
    rw [← move, show d^(n+1) = 0 from nil, map_zero, mul_zero]
  have shift : ∑ i ∈ Finset.range (n+1), b i * T (d^i) =
      T d * ∑ i ∈ Finset.range (n+1), c i := by
    rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ _ n, top]
    simp only [move]
    simp
  have atSource : ∑ i ∈ Finset.range (n+1), d^i * T (b i) =
      T v * ∑ i ∈ Finset.range (n+1), c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [jet i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    exact mul_left_comm ..
  simp only [map_sum, T.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [atSource, shift, ← add_mul, show T v + T d = T u by simp [d]]

open Matrix in
/-- The monomial column at the transported scalar displacement is
a particular solution in the ambient field. Its constants relative to
the chosen fundamental matrix come from the original constant field. -/
theorem particular {C L ι : Type*} [Field C] [Field L] [Algebra C L]
    [Fintype ι] [DecidableEq ι] (T : Derivation C L L)
    (constants : ∀ a, T a = 0 → ∃ b, algebraMap C L b = a)
    (A U V : Matrix ι ι L) (uv : U * V = 1) (vu : V * U = 1)
    (fund : U.map T = A * U) (y : ι → L) (sol : T ∘ y = A *ᵥ y) :
    ∃ b : ι → C, y = U *ᵥ (algebraMap C L ∘ b) := by
  let c := V *ᵥ y
  have eq : U *ᵥ c = y := by rw [show c = V *ᵥ y from rfl, mulVec_mulVec, uv, one_mulVec]
  have diff : T ∘ (U *ᵥ c) = U *ᵥ (T ∘ c) + U.map T *ᵥ c := by
    funext i
    simp only [Function.comp_apply, mulVec_apply_eq_sum, Pi.add_apply, Matrix.map_apply,
      map_sum, T.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [eq, sol, fund, ← mulVec_mulVec, eq] at diff
  have zero : U *ᵥ (T ∘ c) = 0 := add_right_cancel (diff.symm.trans (zero_add _).symm)
  have flat : T ∘ c = 0 := by
    simpa [mulVec_mulVec, vu] using congrArg (V *ᵥ ·) zero
  choose b hb using fun i => constants (c i) (congrFun flat i)
  exact ⟨b, by rw [show algebraMap C L ∘ b = c from funext hb, eq]⟩

/-- Symmetrized pair of adjoints. -/
def pair {V : Type*} [Add V] (op : V → V → V) (u v y : V) :=
  op u (op v y) + op v (op u y)

/-- The degree-five word written in three pairings. This form avoids
needing a separate alternation convention in the two calculations. -/
def terminal {V : Type*} [AddGroup V] (op : V → V → V) (a b c d y : V) :=
  pair op (op a b) (op c d) y - pair op (op a c) (op b d) y +
    pair op (op a d) (op b c) y

section Vertical
variable (D : Derivation ℤ K K)

def vertical (a b : K) := a * D b - b * D a

/-- `D` can lower the order by one. Multiplication by a vertical
coefficient vanishing at the joint origin restores that order. -/
theorem preserves (I : Ideal K) {a : K} (ha : a ∈ I) (n : ℕ)
    {b : K} (hb : b ∈ I^n) : a * D b ∈ I^n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hb ⊢
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro x hx y hy
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, mul_left_comm a y,
        mul_comm y]
      exact add_mem (Ideal.mul_mem_mul hx (I.mul_mem_right _ ha))
        (Ideal.mul_mem_mul (ih hx) hy)
    · intro x y hx hy
      rw [map_add, mul_add]
      exact add_mem hx hy

/-- The bracket on vertical jets is independent of both lifts, even
though differentiation alone may fail to descend to the quotient. -/
theorem truncate (I : Ideal K) (n : ℕ) {a b a' b' : K} (ha : a ∈ I) (hb : b' ∈ I)
    (ea : a - a' ∈ I^n) (eb : b - b' ∈ I^n) :
    vertical D a b - vertical D a' b' ∈ I^n := by
  have first := sub_mem (preserves D I ha n eb) ((I^n).mul_mem_right (D a) eb)
  have second := sub_mem ((I^n).mul_mem_right (D b') ea) (preserves D I hb n ea)
  convert add_mem first second using 1
  simp only [vertical, map_sub]
  ring

private theorem minor (a b : K) :
    D (vertical D a b) = a * D (D b) - b * D (D a) := by
  simp only [vertical, map_sub, D.leibniz, smul_eq_mul]
  ring

private theorem sym (u v y : K) :
    pair (vertical D) u v y = 2*(u*v)*D (D y) - D (u*v)*D y +
      (4*D u*D v - D (D (u*v)))*y := by
  simp only [pair, vertical, D.leibniz, smul_eq_mul, map_add, map_sub]
  ring

/-- St₅ on coefficients of vector fields in one evolving variable.
The two cancellations are the minor relations for `(a,Da)` and `(a,D²a)`. -/
theorem scalar (a b c d y : K) : terminal (vertical D) a b c d y = 0 := by
  let f := vertical D
  have p : f a b * f c d - f a c * f b d + f a d * f b c = 0 := by
    unfold f vertical
    ring
  have q : D (f a b) * D (f c d) - D (f a c) * D (f b d) + D (f a d) * D (f b c) = 0 := by
    simp only [f, minor]
    ring
  have p' := congrArg D p
  have p'' := congrArg D p'
  simp only [map_add, map_sub, map_zero, f] at p' p''
  unfold f at p q
  unfold terminal
  rw [sym, sym, sym]
  linear_combination 2 * D (D y) * p - D y * p' + 4 * y * q - y * p''

/-- On a scalar block the inserted terminal kills the word even
before summing over the outer permutations. -/
theorem scalarWord (a b c d y : K) (l : List K) :
    l.foldl (fun z u => vertical D u z) (terminal (vertical D) a b c d y) = 0 := by
  rw [scalar]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, show vertical D i 0 = 0 by simp [vertical]]
    exact ih
end Vertical

section Plane
variable (X P : Derivation ℤ K K) (x p : K)

def poisson (a b : K) := X a * P b - P a * X b

/-- `H i = x^(i+1) p` is the weight-i Witt Hamiltonian. -/
def H (i : ℕ) := x^(i+1) * p

private theorem factor {a b : K} (ax : X a = 0) (ap : P a = 0)
    (bx : X b = 0) (bp : P b = 0) (u v : K) :
    poisson X P (a*u) (b*v) = a*b*poisson X P u v := by
  simp only [poisson, Derivation.leibniz, smul_eq_mul, ax, ap, bx, bp]
  ring

variable (xx : X x = 1) (xp : X p = 0) (px : P x = 0) (pp : P p = 1)
include xx xp px pp

private theorem cross (a c : ℕ) :
    poisson X P (x^(a+2)) (x^c*p^2) = (2*((a : K)+2))*H x p (a+c) := by
  simp only [poisson, H, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, xx, xp, px, pp, Nat.cast_add, Nat.cast_ofNat]
  rw [show a+2-1 = a+1 by omega]
  simp only [pow_add]
  ring

private theorem witt (i j : ℕ) :
    poisson X P (H x p i) (H x p j) = ((i : K)-j)*H x p (i+j) := by
  unfold H
  simp only [poisson, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, xx, xp, px, pp, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  simp only [pow_add]
  ring

private theorem twice (i j e : ℕ) (a b : K) (ax : X a = 0) (ap : P a = 0)
    (bx : X b = 0) (bp : P b = 0) :
    poisson X P (a*H x p i) (poisson X P (b*H x p j) (H x p e)) =
      a*b*((j : K)-e)*((i : K)-j-e)*H x p (i+j+e) := by
  have inner : poisson X P (b*H x p j) (H x p e) =
      (b*((j : K)-e))*H x p (j+e) := by
    simpa only [one_mul, mul_one, witt X P x p xx xp px pp, mul_assoc] using
      factor X P bx bp (show X 1 = 0 by simp) (show P 1 = 0 by simp) (H x p j) (H x p e)
  rw [inner, factor X P ax ap, witt X P x p xx xp px pp, Nat.cast_add, ← Nat.add_assoc]
  · ring
  · simp [X.leibniz, bx]
  · simp [P.leibniz, bp]

theorem plane (a b c d e : ℕ) :
    terminal (poisson X P) (x^(a+2)) (x^(b+2)) (x^c*p^2) (x^d*p^2) (H x p e) =
      16*((a : K)+2)*(b+2 : K)*((a : K)-b)*((c : K)-d)*H x p (a+b+c+d+e) := by
  have zero : poisson X P (x^(a+2)) (x^(b+2)) = 0 := by
    simp [poisson, P.leibniz_pow, px]
  have left (u y : K) : pair (poisson X P) 0 u y = 0 := by simp [pair, poisson]
  have const (D : Derivation ℤ K K) (n : ℕ) : D (2*((n : K)+2)) = 0 := by
    have h : D 2 = 0 := D.map_natCast 2
    simp [D.leibniz, h]
  unfold terminal
  rw [zero, left]
  simp only [pair, cross X P x p xx xp px pp]
  have law (i j m n : ℕ) := twice X P x p xx xp px pp i j e _ _
    (const X m) (const P m) (const X n) (const P n)
  rw [law, law, law, law]
  simp only [Nat.cast_add]
  rw [show a+c+(b+d) = a+b+c+d by omega, show b+d+(a+c) = a+b+c+d by omega,
    show a+d+(b+c) = a+b+c+d by omega, show b+c+(a+d) = a+b+c+d by omega]
  ring

/-- All five inputs are even Hamiltonians of degree at least four
when `s > 0`. The output has filtration index `7*s`. -/
theorem scaled (s : ℕ) :
    terminal (poisson X P) (x^(2*s+2)) (x^(4*s+2)) (x^(2*s)*p^2)
      (x^(4*s)*p^2) (H x p (2*s)) =
    (↑(64*s^2*(2*s+2)*(4*s+2) : ℕ) : K) * H x p (14*s) := by
  rw [plane X P x p xx xp px pp, show 2*s+4*s+2*s+4*s+2*s = 14*s by omega]
  push_cast
  ring
end Plane

section Mixed
open ReturnIdentity
variable {F : Type*} [Field F] [CharZero F]
    (X P : Derivation ℤ F F) (x p : F)
    (xx : X x = 1) (xp : X p = 0) (px : P x = 0) (pp : P p = 1)
include xx xp px pp

private theorem applyWord (k : ℕ) (hk : 0 < k) (q : ℕ) (l : List ℕ) (c : ℤ) :
    l.foldl (fun z i => poisson X P (-((k : F)⁻¹)*H x p (k*i)) z)
        ((c : F)*H x p (k*q)) =
      (↑(weight q l * c) : F)*H x p (k*(q+l.sum)) := by
  induction l generalizing q c with
  | nil => simp [weight]
  | cons i l ih =>
    have flat (D : Derivation ℤ F F) : D (-((k : F)⁻¹)) = 0 := by
      simp [D.leibniz_inv]
    have step : poisson X P (-((k : F)⁻¹)*H x p (k*i)) ((c : F)*H x p (k*q)) =
        (↑(((q : ℤ)-i)*c) : F)*H x p (k*(q+i)) := by
      rw [factor X P (flat X) (flat P) (X.map_intCast c) (P.map_intCast c),
        witt X P x p xx xp px pp, Nat.mul_add, Nat.add_comm (k*q)]
      push_cast
      rw [← mul_sub, ← mul_assoc, ← mul_assoc, neg_mul, neg_mul, mul_right_comm _ _ (k : F),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]
      ring
    rw [List.foldl_cons, step, ih, weight, List.sum_cons, ← Nat.add_assoc,
      mul_comm ((q : ℤ)-i) (weight _ _), mul_assoc]

/-- The inserted terminal and the outer word together, as an actual
Poisson calculation. One choice of spacers works at every scale. -/
theorem mixed {r : ℕ} (a : Fin r → ℕ) (inj : Function.Injective a)
    (q : ℕ) (pos : 0 < q) (big : ∀ i, a i < q) :
    ∃ rows : Rows r, rows.map Prod.fst = List.finRange r ∧
      (∀ u ∈ rows, ∀ i ∈ u.2, 0 < i) ∧
      ∀ t : ℕ, 0 < t →
        let s := t*q
        let k := 14*t
        let y := terminal (poisson X P) (x^(2*s+2)) (x^(4*s+2)) (x^(2*s)*p^2)
          (x^(4*s)*p^2) (H x p (2*s))
        (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
          (word (a ∘ π) rows).foldl
            (fun z i => poisson X P (-((k : F)⁻¹)*H x p (k*i)) z) y) ≠ 0 := by
  obtain ⟨rows, order, good, same, nz⟩ := separate a inj q pos big
  refine ⟨rows, order, good, ?_⟩
  intro t ht s k y
  let b := 64*s^2*(2*s+2)*(4*s+2)
  have hs : 0 < s := Nat.mul_pos ht pos
  have hk : 0 < k := Nat.mul_pos (by decide) ht
  have init : y = (↑(b : ℤ) : F)*H x p (k*q) := by
    rw [Int.cast_natCast, show k*q = 14*s by exact Nat.mul_assoc ..]
    exact scaled X P x p xx xp px pp s
  have hx : x ≠ 0 := by rintro rfl; simp at xx
  have hp : p ≠ 0 := by rintro rfl; simp at pp
  have visible : H x p (k*(q+(word a rows).sum)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx) hp
  have hb : (b : F) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold b; positivity)
  have test := mul_ne_zero (mul_ne_zero (Int.cast_ne_zero (α := F) |>.mpr nz) hb) visible
  simp only [init, applyWord X P x p xx xp px pp k hk, same]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc]
  simpa only [Units.smul_def, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id, Finset.sum_mul]
    using test
end Mixed
end ThreeBody.ScalarGate
