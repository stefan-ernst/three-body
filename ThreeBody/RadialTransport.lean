module

public import ThreeBody.LaunchVariation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-220. Pair a Cartesian column of a Newtonian motion with a
column of its variation. Only the change of the inverse cubes survives.
Then separate the spin image from the axial response. -/
@[expose] public noncomputable section
namespace ThreeBody.RadialTransport
open LaunchVariation Matrix

def mixed (m : Body → ℝ) (p v u w : Triple) (a b : Fin 3) :=
  ∑ i, m i * (p i a * w i b - v i a * u i b)

def source (m : Body → ℝ) (p u : Triple) (a b : Fin 3) (i j : Body) :=
  3 * m i * m j * (p j a - p i a) * (p j b - p i b) *
    radial p u i j / separation (p i) (p j) ^ 5

private theorem paired (m : Body → ℝ) (p u : Triple) (a b : Fin 3) :
    (∑ i, m i * (p i a * linear m p u i b - accel m p i a * u i b)) =
      source m p u a b 0 1 + source m p u a b 0 2 + source m p u a b 1 2 := by
  have flip (i j : Body) : radial p u j i = radial p u i j := by
    simp [radial, dot, Fin.sum_univ_three]
    ring
  simp [linear, accel, source, Fin.sum_univ_three]
  rw [separation_symm (p 1) (p 0), separation_symm (p 2) (p 0),
      separation_symm (p 2) (p 1), flip 0 1, flip 0 2, flip 1 2]
  ring

variable {m : Body → ℝ} {I : Set ℝ} {x v u w : Path 3} {s t : ℝ}

theorem mixed_rate (H : Solves m I x v) (A : Tangent m I x u w)
    (ht : t ∈ I) (a b : Fin 3) :
    HasDerivAt (fun r => mixed m (x r) (v r) (u r) (w r) a b)
      (source m (x t) (u t) a b 0 1 + source m (x t) (u t) a b 0 2 +
        source m (x t) (u t) a b 1 2) t := by
  rw [← paired]
  apply HasDerivAt.fun_sum (A := fun i r =>
    m i * (x r i a * w r i b - v r i a * u r i b))
  intro i _
  apply ((((H.velocity t ht i a).fun_mul (A.velocity t ht i b)).fun_sub
    ((H.gravity t ht i a).fun_mul (A.position t ht i b))).const_mul (m i)).congr_deriv
  ring

/-- A primitive can be taken with either sign of the observation date. -/
theorem transfer (H : Solves m I x v) (A : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (a b : Fin 3) (P : ℝ → ℝ)
    (hP : ∀ r ∈ I, HasDerivAt P (source m (x r) (u r) a b 0 1 +
      source m (x r) (u r) a b 0 2 + source m (x r) (u r) a b 1 2) r) :
    mixed m (x t) (v t) (u t) (w t) a b - mixed m (x s) (v s) (u s) (w s) a b =
      P t - P s := by
  let f := fun r => mixed m (x r) (v r) (u r) (w r) a b - P r
  have d (r) (hr : r ∈ I) : HasDerivAt f 0 r := by
    simpa only [sub_self] using (mixed_rate H A hr a b).fun_sub (hP r hr)
  have e := ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv) ht hs
  unfold f at e
  linarith only [e]

/-- `F` contains the phase columns, `Y` their first variations.
The expression on the left only needs the differentiated Gram matrix,
the base frame and the mixed pairings. -/
theorem spin_image {n d : ℕ} (F Y : Matrix (Fin n) (Fin d) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Jᵀ = -J) :
    (Y * Fᵀ + F * Yᵀ) * J * F + F * (Fᵀ * J * Y)ᵀ =
      Y * (Fᵀ * J * F) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ, Matrix.add_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel_right]

/-- After removing the two transverse dyads one has just `y nᵀ + n yᵀ`.
Two contractions suffice, with a single nonzero phase norm. -/
theorem axial {d : ℕ} (n y : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i j, S i j = y i * n j + n i * y j)
    (hn : n ⬝ᵥ n ≠ 0) (i : Fin d) :
    y i = (S.mulVec n i - n i * (n ⬝ᵥ S.mulVec n) / (2 * (n ⬝ᵥ n))) / (n ⬝ᵥ n) := by
  have h (j) : S.mulVec n j = y j * (n ⬝ᵥ n) + n j * (y ⬝ᵥ n) := by
    simp only [mulVec, dotProduct, hS, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]
  have e : n ⬝ᵥ S.mulVec n = 2 * (n ⬝ᵥ n) * (y ⬝ᵥ n) := by
    have a : n ⬝ᵥ S.mulVec n = (n ⬝ᵥ y) * (n ⬝ᵥ n) + (n ⬝ᵥ n) * (y ⬝ᵥ n) := by
      unfold dotProduct
      simp only [h, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [a, dotProduct_comm n y]
    ring
  rw [e, h]
  field_simp
  ring

theorem vertical_blind (p u : Triple) (hp : ∀ i, p i 2 = 0)
    (hu : ∀ i, u i 0 = 0 ∧ u i 1 = 0) (i j : Body) : radial p u i j = 0 := by
  simp [radial, dot, Fin.sum_univ_three, hp, (hu i).1, (hu i).2, (hu j).1, (hu j).2]

/-- Outward equal and opposite momentum increments. -/
def kick (m : Body → ℝ) (p : Triple) (i j : Body) : Triple := fun l k =>
  (if l = j then (p j k - p i k) / m j else 0) -
  (if l = i then (p j k - p i k) / m i else 0)

theorem kick_pair (hm : ∀ l, 0 < m l) (p z : Triple) (i j : Body) :
    pair m z (kick m p i j) = radial p z i j := by
  have term (l : Body) : m l * dot (z l) (kick m p i j l) =
      (if l = j then dot (p j - p i) (z j) else 0) -
      (if l = i then dot (p j - p i) (z i) else 0) := by
    by_cases hj : l = j <;> by_cases hi : l = i
    · subst j; subst i; simp [dot, kick]
    · subst j
      simp [dot, kick, hi, Fin.sum_univ_three]
      have h := hm l
      field_simp
    · subst i
      simp [dot, kick, hj, Fin.sum_univ_three]
      have h := hm l
      field_simp
    · simp [dot, kick, hi, hj]
  simp only [pair, term, Finset.sum_sub_distrib]
  simp [radial, dot, mul_sub, Finset.sum_sub_distrib]

/-- Pulling the impulse at `s` back to `t` represents the distance row
at `s` against *every* tangent, including when `t` precedes `s`. -/
theorem kick_dual {y z : Path 3} (H : Solves m I x v)
    (A : Tangent m I x u w) (B : Tangent m I x y z)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (i j : Body) (hy : y s = 0) (hz : z s = kick m (x s) i j) :
    pair m (u t) (z t) - pair m (w t) (y t) = radial (x s) (u s) i j := by
  rw [wronskian A B ho hc hs ht, hy, hz, kick_pair H.positive]
  simp [pair, dot]

theorem reciprocity {y z : Path 3} (H : Solves m I x v)
    (A : Tangent m I x u w) (B : Tangent m I x y z)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (i j k l : Body) (hy : y s = 0) (hz : z s = kick m (x s) i j)
    (hu : u t = 0) (hw : w t = kick m (x t) k l) :
    radial (x t) (y t) k l = -radial (x s) (u s) i j := by
  rw [← kick_dual H A B ho hc hs ht i j hy hz, hu, hw,
    pair_comm m (kick m (x t) k l), kick_pair H.positive]
  simp [pair, dot]

/-- The first nonscalar force jet separates the remaining skew.
`a,b,c` are the entries of a symmetric two-by-two matrix, and `d`
is the sole upper entry of the skew variation. -/
theorem detect_skew {a b c d : ℝ} (hn : b ≠ 0 ∨ a ≠ c)
    (h₀ : -2*b*d = 0) (h₁ : (a-c)*d = 0) : d = 0 := by
  rcases hn with hb | hac
  · exact (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero (by norm_num) hb)
  · exact (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hac)

/-- Use the rank of the stacked positions and velocities, even if the
positions alone have lost rank. Exactly rotations are invisible to the
first variation of the full phase Gram matrix. -/
theorem gram_kernel {d : ℕ} (F Y : Matrix (Fin 4) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin 4) ℝ) (left : A * F = 1) :
    Y * Fᵀ + F * Yᵀ = 0 ↔
      ∃ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ = -R ∧ Y = F * R := by
  constructor
  · intro h
    have right : Fᵀ * Aᵀ = 1 := by rw [← transpose_mul, left, transpose_one]
    have e := congrArg (fun M => M * Aᵀ) h
    simp only [Matrix.add_mul, Matrix.mul_assoc, right, Matrix.mul_one,
      Matrix.zero_mul] at e
    have k := congrArg (fun M => A * M) e
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, left, Matrix.one_mul,
      Matrix.mul_zero] at k
    have skew : (A * Y)ᵀ = -(A * Y) := by
      rw [transpose_mul]
      exact neg_eq_of_add_eq_zero_right k |>.symm
    refine ⟨A * Y, skew, ?_⟩
    rw [← transpose_mul, skew, Matrix.mul_neg, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  · rintro ⟨R, hr, rfl⟩
    simp only [transpose_mul, hr, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
      add_neg_cancel]

/-- Twice the infinitesimal Newtonian similarity. At zero it sends
`(p,v)` to `(2p,-v)` and therefore changes angular momentum by itself. -/
theorem similarity (H : Solves m I x v) :
    Tangent m I x (fun r i k => 2*x r i k - 3*r*v r i k)
      (fun r i k => -v r i k - 3*r*accel m (x r) i k) := by
  constructor
  · intro r hr i k
    apply (((H.velocity r hr i k).const_mul 2).fun_sub
      (((hasDerivAt_id' r).const_mul 3).fun_mul (H.gravity r hr i k))).congr_deriv
    ring
  intro r hr i k
  have lin : linear m (x r) (fun i k => 2*x r i k - 3*r*v r i k) i k =
      2 * linear m (x r) (x r) i k - 3*r * linear m (x r) (v r) i k := by
    unfold linear
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · ring
    simp [radial, dot, Fin.sum_univ_three]
    ring
  rw [lin, homogeneous H hr]
  apply (((H.gravity r hr i k).neg).fun_sub
    (((hasDerivAt_id' r).const_mul 3).fun_mul
      ((time_tangent H).velocity r hr i k))).congr_deriv
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end ThreeBody.RadialTransport
