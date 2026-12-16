module

public import ThreeBody.Reduced
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When can we ignore the order of the coefficient matrices?
The first-order generator and its second-order force block have different answers. -/
@[expose] public section
noncomputable section
namespace ThreeBody

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def generator (m : Body → ℝ) (g : Table) : Square 4 := Matrix.of (coeff m g)

def invCube (r : ℝ) := (r ^ 3)⁻¹

theorem invCube_injective : Function.Injective invCube := by
  intro a b h
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (inv_inj.mp h)

-- The lower left block K in A = [0 I; K 0].
def force (m : Body → ℝ) (r : Sides) : Square 2 :=
  let a := invCube r.r01
  let b := invCube r.r02
  let c := invCube r.r12
  Matrix.of ![![-((m 0+m 1)*a + m 2*c), m 2*(c-b)],
              ![m 1*(c-a), -((m 0+m 2)*b + m 1*c)]]

theorem upper_product (m : Body → ℝ) (g h : Table) (i j : Fin 2) :
    (generator m g * generator m h) (i.castAdd 2) (j.castAdd 2) =
      force m (distances h) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, generator, coeff, force, invCube]

variable {m : Body → ℝ}

theorem force_injective (hm : ∀ i, 0 < m i) : Function.Injective (force m) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  have eq (i j : Fin 2) := congrArg (fun K : Square 2 => K i j) h
  have h00 := eq 0 0
  have h01 := eq 0 1
  have h10 := eq 1 0
  simp [force] at h00 h01 h10
  have ha := h10.resolve_right (hm 1).ne'
  have hb := h01.resolve_right (hm 2).ne'
  have hz : invCube z = invCube z' := by
    apply mul_left_cancel₀ (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
    linarith only [h00, congrArg (fun d => (m 0 + m 1) * d) ha]
  rw [hz] at ha hb
  rw [invCube_injective (sub_right_inj.mp ha), invCube_injective (sub_right_inj.mp hb),
      invCube_injective hz]

theorem generator_commute_iff (hm : ∀ i, 0 < m i) (g h : Table) :
    Commute (generator m g) (generator m h) ↔ distances g = distances h := by
  constructor
  · intro he
    apply force_injective hm
    ext i j
    rw [← upper_product m h g, ← upper_product m g h, he.eq]
  · intro he
    have same : generator m g = generator m h := by unfold generator coeff; rw [he]
    rw [same]

-- Subtract the common inverse cube. The remaining two numbers describe
-- the non-isotropic part of K without dividing by a possibly zero difference.
def contrast (r : Sides) : Fin 2 → ℝ :=
  ![invCube r.r01 - invCube r.r12, invCube r.r02 - invCube r.r12]

def wedge (r s : Sides) : ℝ :=
  contrast r 0 * contrast s 1 - contrast r 1 * contrast s 0

def massBracket (m : Body → ℝ) : Square 2 :=
  Matrix.of ![![-(m 1*m 2), (m 0+m 1)*m 2], ![-((m 0+m 2)*m 1), m 1*m 2]]

theorem force_bracket (m : Body → ℝ) (r s : Sides) :
    force m r * force m s - force m s * force m r = wedge r s • massBracket m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, force, wedge, contrast, massBracket] <;> ring

theorem force_commute_iff (hm : ∀ i, 0 < m i) (r s : Sides) :
    Commute (force m r) (force m s) ↔ wedge r s = 0 := by
  rw [commute_iff_eq, ← sub_eq_zero, force_bracket]
  have ne : massBracket m ≠ 0 := by
    intro h
    have h00 := congrArg (fun K : Square 2 => K 0 0) h
    exact (neg_ne_zero.mpr (mul_pos (hm 1) (hm 2)).ne') (by simpa [massBracket] using h00)
  rw [smul_eq_zero, or_iff_left ne]

-- Conjugation by the same invertible matrix at both instants preserves the test.
def rebase {n : ℕ} (S : (Square n)ˣ) (K : Square n) : Square n := ↑S * K * ↑S⁻¹

theorem commute_rebase {n : ℕ} (S : (Square n)ˣ) (K L : Square n) :
    Commute (rebase S K) (rebase S L) ↔ Commute K L := by
  have prod (P Q : Square n) : rebase S P * rebase S Q = rebase S (P * Q) := by
    simp [rebase, mul_assoc]
  have inj : Function.Injective (rebase S) := by
    intro P Q he
    have := congrArg (rebase S⁻¹) he
    simpa [rebase, mul_assoc] using this
  rw [commute_iff_eq, prod, prod, inj.eq_iff, commute_iff_eq]

-- A clock change rescales the generator. A common position rescaling can
-- also add a multiple of the identity to the second-order force block.
theorem commute_affine {n : ℕ} (K L : Square n) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c d : ℝ) :
    Commute (a • K + c • 1) (b • L + d • 1) ↔ Commute K L := by
  constructor
  · intro h
    have h₁ := h.sub_left ((Commute.one_left _).smul_left c)
    rw [add_sub_cancel_right] at h₁
    have h₂ := h₁.sub_right ((Commute.one_right _).smul_right d)
    rw [add_sub_cancel_right] at h₂
    simpa only [inv_smul_smul₀ ha, inv_smul_smul₀ hb] using
      (h₂.smul_left a⁻¹).smul_right b⁻¹
  · intro h
    exact (((h.smul_left a).smul_right b).add_left ((Commute.one_left _).smul_left c)).add_right
      ((Commute.one_right _).smul_right d)

theorem generator_clock_iff (hm : ∀ i, 0 < m i) (S : (Square 4)ˣ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (g h : Table) :
    Commute (rebase S (a • generator m g)) (rebase S (b • generator m h)) ↔
      distances g = distances h := by
  rw [commute_rebase, ← generator_commute_iff hm]
  simpa only [zero_smul, add_zero] using
    commute_affine (generator m g) (generator m h) ha hb 0 0

-- For r₀₁ = r₀₂, the mass-weighted sum m₁q₁ + m₂q₂ and the difference
-- q₂ − q₁ see scalar forces in a single fixed basis. Their rates can still vary.
def isoModes (m : Body → ℝ) : Square 2 := Matrix.of ![![m 1, m 2], ![-1, 1]]

theorem isoModes_injective (hm : ∀ i, 0 < m i) :
    Function.Injective (isoModes m).mulVec := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [isoModes, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv : v 0 = w 0 := by
    apply mul_left_cancel₀ (add_pos (hm 1) (hm 2)).ne'
    linarith only [h0, congrArg (fun a => m 2 * a) h1]
  funext i
  fin_cases i <;> simp <;> linarith

theorem isoModes_diagonalize (m : Body → ℝ) (r : Sides) (he : r.r01 = r.r02) :
    isoModes m * force m r =
      Matrix.diagonal ![-((m 0 + m 1 + m 2) * invCube r.r01),
        -(m 0 * invCube r.r01 + (m 1 + m 2) * invCube r.r12)] * isoModes m := by
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [isoModes, force, Matrix.mul_apply, Fin.sum_univ_two, ← he] <;> ring

end ThreeBody
