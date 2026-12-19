module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! TB-143 / R27. Alternating adjoint words with fixed intervening
letters. The commutative coefficient ring of a matrix block can grow.
On the positive Witt generators one word separates all the permutations.
The variational field, holonomy and recentering are paper arguments. -/

@[expose] public noncomputable section
namespace ThreeBody.ReturnIdentity

section Radial
variable {K : Type*} [Field K] [CharZero K]

/-- Generating polynomials in radial and vertical canonical pairs.
Denominators are cleared before applying the derivations. -/
def cubic (x p z w : K) :=
  69*x^2*p + 46*p^3 + 297*p*z^2 + 54*x*z*w + 54*p*w^2

def quartic (x p z w : K) :=
  1104*(x*p^3 - x^3*p) + 19134*z^3*w + 2259*z*w^3 +
  16*(-720*x*p*z^2 + 90*x*p*w^2 - 3*x^2*z*w + 33*p^2*z*w)

omit [CharZero K] in
private theorem numeral (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n)) = 0 := D.map_natCast n

/-- `D` is the linear oscillator, `B` is the bracket with H₃.
Check both homological equations without using a torus average. -/
theorem normal (D B : Derivation ℤ K K) (x p z w : K)
    (dx : D x = p) (dp : D p = -x) (dz : D z = w) (dw : D w = -6*z)
    (bx : B x = 0) (bp : B p = -3*x^2 - 9*z^2) (bz : B z = 0) (bw : B w = -18*x*z) :
    D (cubic x p z w) / 69 = -x^3 - 9*x*z^2 ∧
    3*x^4/2 + 18*x^2*z^2 - 189*z^4/4 + B (cubic x p z w) / 138 -
      D (quartic x p z w) / 2944 =
      (let X := (x^2+p^2)/2; let Y := (6*z^2+w^2)/2;
       -(3*X^2/2 + 123*X*Y/46 + 2259*Y^2/736)) := by
  constructor <;>
    simp only [cubic, quartic, map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, numeral, smul_eq_mul, nsmul_eq_mul, dx, dp, dz, dw, bx, bp,
      bz, bw] <;> ring

end Radial

/-- This applies to any multilinear word, with all nonalternating
arguments fixed, over a commutative ring including one with nilpotents. -/
theorem matrix {R : Type*} [CommRing R] {d r : ℕ} (large : d*d < r)
    (f : (Fin r → Matrix (Fin d) (Fin d) R) →ₘₗ[R] Matrix (Fin d) (Fin d) R)
    (v : Fin r → Matrix (Fin d) (Fin d) R) :
    ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • f (fun i => v (π i)) = 0 := by
  have h : MultilinearMap.alternatization f = 0 := by
    apply (Matrix.stdBasis R (Fin d) (Fin d)).ext_alternating
    intro w hw
    have small := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_prod, Fintype.card_fin] at small
    exact (large.not_ge small).elim
  simpa only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    zero_apply] using congrArg (fun g => g v) h

/-- Coefficient of the nested word, reading from the innermost
adjoint out. The terminal letter is `e_q`; `[e_i,e_q]=(q-i)e_(q+i)`. -/
def weight : ℕ → List ℕ → ℤ
  | _, [] => 1
  | q, i :: l => ((q : ℤ) - i) * weight (q+i) l

theorem weight_append (q : ℕ) (a b : List ℕ) :
    weight q (a ++ b) = weight q a * weight (q + a.sum) b := by
  induction a generalizing q with
  | nil => simp [weight]
  | cons i l ih => simp [weight, ih, add_assoc, mul_assoc]

/-- Kill every unwanted branch by an adjoint at its current index.
The surviving indices are all shifted by the same amount. -/
private def block : ℕ → List ℕ → List ℕ
  | _, [] => []
  | q, j :: l => (q+j) :: block (q+(q+j)) l

private theorem block_pos (q : ℕ) (hq : 0 < q) (l : List ℕ) :
    ∀ i ∈ block q l, 0 < i := by
  induction l generalizing q with
  | nil => simp [block]
  | cons j l ih =>
    rw [block]
    exact List.forall_mem_cons.mpr ⟨by omega, ih _ (by omega)⟩

private theorem survives (q j : ℕ) (l : List ℕ) :
    weight (q+j) (block q l) ≠ 0 ↔ j ∉ l := by
  induction l generalizing q with
  | nil => simp [block, weight]
  | cons i l ih =>
    rw [block, weight, show q+j+(q+i) = q+(q+i)+j by omega, mul_ne_zero_iff, ih]
    simp [sub_eq_zero, not_or]

variable {r : ℕ}

/-- A row consists of one alternating slot followed by fixed spacers. -/
abbrev Rows (r : ℕ) := List (Fin r × List ℕ)

def word (a : Fin r → ℕ) (p : Rows r) : List ℕ :=
  p.flatMap fun s => a s.1 :: s.2

private theorem select (a : Fin r → ℕ) (inj : Function.Injective a)
    (q : ℕ) (pos : 0 < q) (big : ∀ i, a i < q) (slots : List (Fin r)) :
    ∃ p : Rows r, p.map Prod.fst = slots ∧ (∀ s ∈ p, ∀ n ∈ s.2, 0 < n) ∧
      ∀ π : Equiv.Perm (Fin r), weight q (word (a ∘ π) p) ≠ 0 ↔ ∀ i ∈ slots, π i = i := by
  induction slots generalizing q with
  | nil => exact ⟨[], rfl, by simp, by simp [word, weight]⟩
  | cons i l ih =>
    let other := ((List.finRange r).erase i).map a
    have wrong (j : Fin r) : a j ∉ other ↔ j = i := by
      unfold other
      rw [List.mem_map]
      simp only [inj.eq_iff, exists_eq_right]
      by_cases h : j = i
      · subst j
        exact iff_of_true (List.nodup_finRange r |>.not_mem_erase) rfl
      · simp [List.mem_erase_of_ne h, h]
    let b := block q other
    obtain ⟨p, hp, good, test⟩ := ih (q + a i + b.sum) (by omega)
      (fun j => lt_of_lt_of_le (big j) (by omega))
    refine ⟨(i,b) :: p, by simp [hp], List.forall_mem_cons.mpr ⟨block_pos q pos _, good⟩, ?_⟩
    intro π
    rw [show word (a ∘ π) ((i,b) :: p) = a (π i) :: (b ++ word (a ∘ π) p) by
      simp [word], weight, weight_append, mul_ne_zero_iff, mul_ne_zero_iff, survives, wrong,
      List.forall_mem_cons]
    have ne : (q : ℤ) - a (π i) ≠ 0 := by have := big (π i); omega
    by_cases h : π i = i
    · simp [h, test, show (q : ℤ) - a i ≠ 0 by simpa [h] using ne]
    · simp [h]

private theorem total (a : Fin r → ℕ) (p : Rows r) :
    (word a p).sum = ((p.map Prod.fst).map a).sum + (p.map fun s => s.2.sum).sum := by
  induction p with
  | nil => simp [word]
  | cons s p ih =>
    rw [show word a (s :: p) = (a s.1 :: s.2) ++ word a p by rfl, List.sum_append, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Every permutation has the same final index, and exactly the identity
contributes to its coefficient. All fixed letters also have positive index. -/
theorem separate (a : Fin r → ℕ) (inj : Function.Injective a)
    (q : ℕ) (pos : 0 < q) (big : ∀ i, a i < q) :
    ∃ p : Rows r, p.map Prod.fst = List.finRange r ∧ (∀ s ∈ p, ∀ n ∈ s.2, 0 < n) ∧
      (∀ π : Equiv.Perm (Fin r), (word (a ∘ π) p).sum = (word a p).sum) ∧
      (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • weight q (word (a ∘ π) p)) ≠ 0 := by
  obtain ⟨p, hp, good, test⟩ := select a inj q pos big (List.finRange r)
  refine ⟨p, hp, good, fun π => ?_, ?_⟩
  · rw [total, total, hp, ← List.ofFn_id, List.map_ofFn, List.map_ofFn, List.sum_ofFn,
      List.sum_ofFn, Function.comp_id, Function.comp_id]
    exact congrArg (· + _) (Equiv.sum_comp π a)
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [map_one, one_smul]
      exact (test 1).mpr fun _ _ => rfl
    intro π _ hπ
    have zero : weight q (word (a ∘ π) p) = 0 := by
      by_contra h
      exact hπ (Equiv.ext fun i => (test π).mp h i (List.mem_finRange i))
    rw [zero, smul_zero]

section Filtered
variable {V : Type*} [AddCommGroup V]

/-- `L j` records pairs `(c,v)` for which `v` equals `c e_j` up to
higher indices. No basis or linear independence beyond the cutoff
is needed. `v i` is the chosen representative of the i-th input. -/
private theorem leading (L : ℕ → AddSubgroup (ℤ × V)) (op : V → V → V) (v : ℕ → V)
    (step : ∀ i j c u, (1, v i) ∈ L i → (c, u) ∈ L j →
      (((j : ℤ) - i) * c, op (v i) u) ∈ L (j+i))
    (q : ℕ) (c : ℤ) (u : V) (hu : (c,u) ∈ L q) (l : List ℕ)
    (letters : ∀ i ∈ l, (1,v i) ∈ L i) :
    (weight q l * c, l.foldl (fun x i => op (v i) x) u) ∈ L (q + l.sum) := by
  induction l generalizing q c u with
  | nil => simpa [weight] using hu
  | cons i l ih =>
    obtain ⟨hi, rest⟩ := List.forall_mem_cons.mp letters
    rw [weight, List.foldl_cons, List.sum_cons, ← add_assoc, mul_comm ((q : ℤ) - i),
      mul_assoc]
    exact ih _ _ _ (step i q c u hi hu) rest

/-- Higher-index errors at the inputs cannot cancel the signed word.
`L` need distinguish leading coefficients only at the final index. -/
theorem detected (a : Fin r → ℕ) (q : ℕ) (p : Rows r)
    (same : ∀ π : Equiv.Perm (Fin r), (word (a ∘ π) p).sum = (word a p).sum)
    (nz : (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • weight q (word (a ∘ π) p)) ≠ 0)
    (L : ℕ → AddSubgroup (ℤ × V)) (op : V → V → V) (v : ℕ → V)
    (step : ∀ i j c u, (1, v i) ∈ L i → (c, u) ∈ L j →
      (((j : ℤ) - i) * c, op (v i) u) ∈ L (j+i))
    (endpt : (1, v q) ∈ L q) (slots : ∀ i, (1, v (a i)) ∈ L (a i))
    (fixed : ∀ s ∈ p, ∀ i ∈ s.2, (1, v i) ∈ L i)
    (visible : ∀ c, (c,0) ∈ L (q + (word a p).sum) → c = 0) :
    (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
      (word (a ∘ π) p).foldl (fun x i => op (v i) x) (v q)) ≠ 0 := by
  let J := L (q + (word a p).sum)
  have h (π : Equiv.Perm (Fin r)) :
      (weight q (word (a ∘ π) p),
        (word (a ∘ π) p).foldl (fun x i => op (v i) x) (v q)) ∈ J := by
    have e := leading L op v step q 1 _ endpt (word (a ∘ π) p) (by
      intro i hi
      obtain ⟨s, hs, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact slots _
      · exact fixed s hs _ hi)
    rw [mul_one, same] at e
    exact e
  have sum := sum_mem (S := J) (t := Finset.univ) fun π _ =>
    J.zsmul_mem (h π) (Equiv.Perm.sign π : ℤ)
  intro zero
  apply nz
  apply visible
  rw [← zero]
  have project (z : ℤ × V) (hz : z ∈ J) : (z.1,z.2) ∈ J := hz
  simpa only [Units.smul_def, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] using project _ sum

end Filtered

/-- Modulo a subspace of codimension at most `c`, one of `c+1`
successive blocks can be replaced entirely by later blocks. Thus
every input in that block has a representative in `S` with only
higher-index errors. -/
theorem survivesLoss {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) [FiniteDimensional K (V ⧸ S)]
    (c : ℕ) (loss : Module.finrank K (V ⧸ S) ≤ c)
    (U : ℕ → Submodule K V) (desc : ∀ i, U (i+1) ≤ U i) :
    ∃ j ≤ c, ∀ x ∈ U j, ∃ y ∈ S, x - y ∈ U (j+1) := by
  let A := fun i => (U i).map S.mkQ
  obtain ⟨j, hj, h⟩ : ∃ j ≤ c, Module.finrank K (A j) ≤ Module.finrank K (A (j+1)) := by
    by_contra! bad
    have bound (i : ℕ) (hi : i ≤ c+1) : Module.finrank K (A i) + i ≤ c := by
      induction i with
      | zero => exact (A 0).finrank_le.trans loss
      | succ i ih =>
        have := ih (by omega)
        have := bad i (by omega)
        omega
    have := bound (c+1) le_rfl
    omega
  have eq : A (j+1) = A j :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (desc j)) h
  refine ⟨j, hj, fun x hx => ?_⟩
  have mem : S.mkQ x ∈ A (j+1) := eq.symm ▸ (show S.mkQ x ∈ A j from ⟨x, hx, rfl⟩)
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp mem
  exact ⟨x-z, (Submodule.Quotient.eq S).mp he.symm, by simpa using hz⟩

end ThreeBody.ReturnIdentity
