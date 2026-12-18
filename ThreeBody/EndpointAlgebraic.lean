module

public import ThreeBody.EndpointLeaf
public import ThreeBody.Dynamics
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-104. One isolated real root for an entire endpoint certificate.
Only the constraint needs this parameter. The tables, answer and
physical jet use the original rational data. As for EndpointDomain,
the tests are semantic; real elimination is external. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointAlgebraic
open BlockArc BlockCheck BlockLearn EndpointDomain MvPolynomial

structure Root where
  poly : Polynomial ℤ
  lo : ℚ
  hi : ℚ

def Root.selects (r : Root) (a : ℝ) :=
  (r.lo : ℝ) < a ∧ a < (r.hi : ℝ) ∧ Polynomial.aeval a r.poly = 0

structure Law where
  root : Root
  b : MvPolynomial Coord (Polynomial ℚ)
  bound : ℚ

def Law.atRoot (l : Law) (a : ℝ) : MvPolynomial Coord ℝ :=
  l.b.map (Polynomial.aeval a).toRingHom

def leaf (b : MvPolynomial Coord ℝ) (x : Z) := eval x b = 0

def starts (c : Data) (b : MvPolynomial Coord ℝ) (j : ℕ) (x : Z) :=
  domain c j x ∧ leaf b x

def ends (c : Data) (b : MvPolynomial Coord ℝ) (j : ℕ) (x y : Z) :=
  valid x ∧ leaf b x ∧ link c j x y ∧ leaf b y

structure Check (q : Query) (c : Data) (l : Law) (a : ℝ) : Prop extends
    Tests q c (starts c (l.atRoot a)) (ends c (l.atRoot a)) where
  preserve : ∀ x : Z, ‖x‖ ≤ (c.R:ℝ) →
    |eval x (mkDerivation ℝ (Cell.vector q.m (step q c)) (l.atRoot a))| ≤
      (l.bound:ℝ) * |eval x (l.atRoot a)|
  base : ∀ x y, starts c (l.atRoot a) 0 x → valid y → leaf (l.atRoot a) y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → ends c (l.atRoot a) 0 x y

structure Pass (q : Query) (c : Data) (l : Law) : Prop where
  isolated : ∃! a, l.root.selects a
  tests : ∀ a, l.root.selects a → Check q c l a

variable {q : Query} {c : Data} {l : Law} {a : ℝ}

/-- Separate queries under the root guard give exactly the same
test as checking at the chosen embedding, even for an implication. -/
theorem guarded {r : Root} (unique : ∃! t, r.selects t) (ha : r.selects a)
    (P : ℝ → Prop) : (∀ t, r.selects t → P t) ↔ P a :=
  ⟨fun h => h a ha, fun h _ ht => (unique.unique ha ht) ▸ h⟩

theorem pass_iff (unique : ∃! t, l.root.selects t) (ha : l.root.selects a) :
    Pass q c l ↔ Check q c l a :=
  ⟨fun h => h.tests a ha, fun h => ⟨unique, (guarded unique ha (Check q c l)).mpr h⟩⟩

theorem Check.certified (h : Check q c l a) :
    Certified q c (starts c (l.atRoot a)) (ends c (l.atRoot a)) :=
  ⟨h.toTests, fun _ hx => hx.1.1, fun x y hx hy arc =>
    h.base x y hx hy (EndpointLeaf.propagate arc _ _ hx.2 h.preserve)⟩

theorem sound (h : Pass q c l) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) := by
  obtain ⟨a, ha, _⟩ := h.isolated
  exact (h.tests a ha).certified.sound

section Cofactor

variable {n : ℕ}

def squares (g : Fin n → MvPolynomial Coord ℝ) := ∑ i, g i * g i

theorem leaf_squares (g : Fin n → MvPolynomial Coord ℝ) (x : Z) :
    leaf (squares g) x ↔ ∀ i, eval x (g i) = 0 := by
  simp only [leaf, squares, map_sum, map_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)]
  simp

/-- The cofactor includes the signed cell scale. No inverse of the
constraint Jacobian or independence of the rows is required. -/
theorem preserve_squares (v : Coord → MvPolynomial Coord ℝ)
    (g : Fin n → MvPolynomial Coord ℝ) (U : Fin n → Fin n → MvPolynomial Coord ℝ)
    (cofactor : ∀ i, mkDerivation ℝ v (g i) = ∑ j, U i j * g j)
    (x : Z) {B : ℝ} (bound : ∀ i j, |eval x (U i j)| ≤ B) :
    |eval x (mkDerivation ℝ v (squares g))| ≤ 2 * n * B * |eval x (squares g)| := by
  let z := fun i => eval x (g i)
  have pair (i j : Fin n) :
      |2 * z i * (eval x (U i j) * z j)| ≤ B * (z i * z i + z j * z j) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * |z i| * (B * |z j|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg _))
          (by positivity)
      _ = B * (2 * |z i| * |z j|) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (bound i j))
        nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
  have row (i : Fin n) :
      |eval x (mkDerivation ℝ v (g i * g i))| ≤
        B * (n * (z i * z i) + ∑ j, z j * z j) := by
    rw [Derivation.leibniz, cofactor, smul_eq_mul, map_add, map_mul, map_sum, ← two_mul,
      ← mul_assoc, Finset.mul_sum]
    simp only [map_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (fun j _ => pair i j)).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pos : 0 ≤ ∑ i, z i * z i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [squares, map_sum, map_mul]
  rw [abs_of_nonneg pos]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i _ => row i)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold z
  exact le_of_eq (by ring)

end Cofactor

/-- Synthesize the scalar law in the finite coefficient representation.
`U` is the cofactor of the unsigned field, multiplied by the signed
step. Its evaluated entries must be bounded on the entire box. -/
def ofList (r : Root) {n : ℕ} (g : Fin n → MvPolynomial Coord (Polynomial ℚ))
    (B : ℚ) : Law :=
  ⟨r, ∑ i, g i * g i, 2 * n * B⟩

theorem specialize (r : Root) {n : ℕ} (g : Fin n → MvPolynomial Coord (Polynomial ℚ))
    (B : ℚ) (t : ℝ) :
    (ofList r g B).atRoot t =
      squares (fun i => (g i).map (Polynomial.aeval t).toRingHom) := by
  simp only [Law.atRoot, ofList, map_sum, map_mul, squares]

/-- Unit masses at rest at the origin and the first two unit vectors.
The energy has zero derivative on every ordinary solution by
`Solves.energy_deriv`, but its launch value is not rational. -/
theorem energy_example :
    let p : Triple := ![![0,0,0], ![1,0,0], ![0,1,0]]
    let E := energy (fun _ => 1) p 0
    let r : Root := ⟨Polynomial.X^2 - 2, 1, 2⟩
    Irrational E ∧ (∃! t, r.selects t) ∧ ∀ t, r.selects t → E = -2 - t/2 := by
  dsimp only
  have eq : energy (fun _ => 1) ![![0,0,0], ![1,0,0], ![0,1,0]] 0 =
      -2 - (Real.sqrt 2)⁻¹ := by
    norm_num [energy, binding, dot, separation, Fin.sum_univ_three]
    ring
  rw [eq]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg 2
  have sel (t : ℝ) : (Root.mk (Polynomial.X^2 - 2) 1 2).selects t ↔ t = Real.sqrt 2 := by
    simp only [Root.selects, Rat.cast_one, Rat.cast_ofNat, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
    constructor
    · rintro ⟨lo, _, poly⟩
      nlinarith
    · rintro rfl
      exact ⟨by nlinarith, by nlinarith, by linarith⟩
  refine ⟨by simpa using irrational_sqrt_two.inv.ratCast_sub (-2),
    ⟨_, (sel _).mpr rfl, fun t => (sel t).mp⟩, fun t ht => ?_⟩
  rw [(sel t).mp ht]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  nlinarith

end ThreeBody.EndpointAlgebraic
