module

public import ThreeBody.PinnedTorus
public import ThreeBody.Reduced
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! TB-56 / R14b. Remove the absolute rotation before forming the
return table. The four columns are mass-normalized Jacobi positions
and velocities, in that order. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ShapeDrift

/-- The only mixed entry missing after differentiating the small
Gram matrix has a derivative involving positions alone. -/
theorem skew_rate {X Y P W : ℝ → V3} {a b c t : ℝ}
    (hx : ∀ k, HasDerivAt (fun s => X s k) (P t k) t)
    (hy : ∀ k, HasDerivAt (fun s => Y s k) (W t k) t)
    (hp : ∀ k, HasDerivAt (fun s => P s k) ((a • X t + b • Y t) k) t)
    (hw : ∀ k, HasDerivAt (fun s => W s k) ((b • X t + c • Y t) k) t) :
    HasDerivAt (fun s => dot (X s) (W s) - dot (Y s) (P s))
      (b*(dot (X t) (X t) - dot (Y t) (Y t)) + (c-a)*dot (X t) (Y t)) t := by
  apply ((dot_deriv hx hw).fun_sub (dot_deriv hy hp)).congr_deriv
  simp [dot, Fin.sum_univ_three]
  ring

abbrev Row := Four → ℝ
def pair (u v : Row) := ∑ k, u k * v k
def quarter (z : Row) : Row := ![-z 2, -z 3, z 0, z 1]
def side (z : Row) : Row := ![-z 1, z 0, z 3, -z 2]
def skew (u v : Row) := pair (quarter u) v

def gramCol (u v z : Row) (i : Four) : Row := u i • u + v i • v + z i • z
def areaRow (u v : Row) (i : Four) : Row := u i • v - v i • u

private theorem expand (u v z w : Row) (i : Four) :
    skew w (gramCol u v z i) =
      u i * skew w u + v i * skew w v + z i * skew w z := by
  simp [gramCol, skew, pair, Fin.sum_univ_four]
  ring

private theorem swap (u v : Row) : skew u v = -skew v u := by
  simp [skew, pair, quarter, Fin.sum_univ_four]
  ring

/-- The transverse oriented areas can be read from the full Gram
matrix and the signed spin, with no division by the triangle area. -/
theorem area_from_gram {u v z : Row} (hu : skew z u = 0) (hv : skew z v = 0)
    (i j : Four) :
    skew (gramCol u v z i) (gramCol u v z j) = skew u v * areaRow u v i j := by
  rw [swap, expand, swap _ u, swap _ v, swap _ z, expand, expand, expand]
  simp only [areaRow, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show skew u u = 0 by linarith [swap u u],
      show skew v v = 0 by linarith [swap v v],
      show skew z z = 0 by linarith [swap z z],
      swap u z, swap v z, swap v u, hu, hv]
  ring

/-- Restore the rank-one axial outer product, leaving only the
choice of sign of the entire row on the orientation cover. -/
theorem axial_from_area {u v z : Row} (hu : skew z u = 0) (hv : skew z v = 0)
    (i j : Four) :
    skew u v * gramCol u v z i j + skew (areaRow u v i) (gramCol u v z j) =
      skew u v * (z i * z j) := by
  have h : skew (areaRow u v i) (gramCol u v z j) =
      u i * skew v (gramCol u v z j) - v i * skew u (gramCol u v z j) := by
    simp [areaRow, skew, pair, quarter, Fin.sum_univ_four]
    ring
  rw [h, expand, expand, show skew u u = 0 by linarith [swap u u],
      show skew v v = 0 by linarith [swap v v], swap v u, swap u z, swap v z, hu, hv]
  simp only [gramCol, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Split the symplectic area into the two orthogonal complex lines
through `z` and `side z`. No choice of a triangle normal is involved. -/
theorem split_area (u v z : Row) :
    pair z z * skew u v =
      pair z u * skew z v - skew z u * pair z v +
      (pair (side z) u * skew (side z) v - skew (side z) u * pair (side z) v) := by
  simp [skew, pair, quarter, side, Fin.sum_univ_four]
  ring

/-- The spin is along the third axis. Nonzero axial row and spin
force a nonzero transverse marker, even at a collinear placement. -/
theorem marker {u v z : Row} (axial : 0 < pair z z)
    (spin : skew u v ≠ 0) (hu : skew z u = 0) (hv : skew z v = 0) :
    0 < pair (side z) u ^ 2 + pair (side z) v ^ 2 := by
  have h := split_area u v z
  rw [hu, hv] at h
  by_cases a : pair (side z) u = 0
  · have b : pair (side z) v ≠ 0 := by
      intro b
      exact mul_ne_zero axial.ne' spin (by simpa [a,b] using h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)

/-- In the rotated rows, the marker lies on the positive first axis
when `r` is chosen positive. -/
theorem align {a b r : ℝ} (h : r^2 = a^2 + b^2) (hr : r ≠ 0) :
    a/r*a + b/r*b = r ∧ a/r*b - b/r*a = 0 ∧ (a/r)^2+(b/r)^2 = 1 := by
  constructor
  · field_simp
    nlinarith
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith

/-- A dot product and a spin-axis oriented area recover both
components in the marker frame. -/
theorem readout {a b r x y : ℝ} (h : r^2 = a^2 + b^2) (hr : r ≠ 0) :
    let X := (a*x+b*y)/r
    let Y := (a*y-b*x)/r
    a/r*X - b/r*Y = x ∧ b/r*X + a/r*Y = y := by
  dsimp
  constructor <;> field_simp
  · linear_combination -x * h
  · linear_combination -y * h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pass to a rotating frame of *any* proposed speed. The sign
of the generator term also applies to a trial with a defect. -/
theorem rotating {Q : ℝ → E →L[ℝ] E} {x : ℝ → E} {t ν : ℝ}
    {R : E →L[ℝ] E} {f : E → E} {b : E}
    (dq : HasDerivAt Q ((-ν) • (R * Q t)) t)
    (dx : HasDerivAt x (f (x t) + b) t)
    (equiv : Q t (f (x t)) = f (Q t (x t))) :
    HasDerivAt (fun s => Q s (x s))
      (f (Q t (x t)) - ν • R (Q t (x t)) + Q t b) t := by
  convert dq.clm_apply dx using 1
  simp [equiv]
  abel

/-- Equivariance differentiated at the identity makes the rotation
column a homogeneous variation of the moving-frame field. -/
theorem column {K : ℝ → E} {t ν : ℝ} {A R : E →L[ℝ] E} {f : E}
    (dk : HasDerivAt K (f - ν • R (K t)) t)
    (equiv : A (R (K t)) = R f) :
    HasDerivAt (fun s => R (K s)) ((A - ν • R) (R (K t))) t := by
  simpa [equiv] using (hasDerivAt_const t R).clm_apply dk

/-- The unknown drift joins the frequency correction as a secular
column. The Gram estimate only needs the base frequencies. -/
theorem drift_secular {h v w : ℝ → E} {t a : ℝ} {A : E →L[ℝ] E} {r : E}
    (dh : HasDerivAt h (A (h t) - (v t + a • w t) + r) t)
    (dv : HasDerivAt v (A (v t)) t) (dw : HasDerivAt w (A (w t)) t) :
    HasDerivAt (fun s => h s + s • (v s + a • w s))
      (A (h t + t • (v t + a • w t)) + r) t := by
  apply PinnedTorus.secular (v := fun s => v s + a • w s) dh
  rw [map_add, map_smul]
  exact dv.add (dw.const_smul a)

/-- The correction at the common endpoint cancels, also for a
noninvertible representative of a quotient map. -/
theorem product_defect {R : Type*} [Ring R] (A B dA dB C₀ C₁ C₂ : R) :
    dB*A + B*dA - C₂*(B*A) + B*A*C₀ =
      (dB - C₂*B + B*C₁)*A + B*(dA - C₁*A + A*C₀) := by
  noncomm_ring

/-- At a putative first doubling, the two endpoint terms and all
insertions together still leave strict room on the chosen strip. -/
theorem strip_margin {Z K h δ : ℝ} (hz : 0 < Z) (hh : 0 ≤ h)
    (ends : h*K ≤ 1/16) (insertions : δ*Z ≤ 1) (depth : h ≤ 1/16) :
    Z + h*(2*K*(2*Z) + δ*(2*Z)^2) < 2*Z := by
  have sum : h*K + h*(δ*Z) ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_left insertions hh]
  linarith [mul_le_mul_of_nonneg_right sum hz.le]

/-- A whole extra turn of room per level keeps every translated
argument in the child interval, without reducing it piecewise. -/
theorem translated {x shift r : ℝ} (box : |x| ≤ r) (step : |shift| ≤ 1) :
    |x+shift| ≤ r+1 := (abs_add_le ..).trans (add_le_add box step)

/-- `A` transports orthogonal representatives, `T` is its transpose
and `B` transports backwards. `J₀`, `J₁` are endpoint forms, `L` the
inverse source form on its range. All are extended by zero. The
ambient map `A` need not have an inverse. -/
theorem reverse_product {R : Type*} [Monoid R] {A T B J₀ J₁ L p q : R}
    (preserves : T * J₁ * A = J₀) (inverse : L * J₀ = p)
    (onto : A * B = q) (source : p * B = B) (target : J₁ * q = J₁) :
    B = L * T * J₁ := by
  calc
    B = p * B := source.symm
    _ = L * (T * J₁ * A) * B := by rw [preserves, inverse]
    _ = L * T * J₁ := by simp only [mul_assoc, onto, target]

end ThreeBody.ShapeDrift
