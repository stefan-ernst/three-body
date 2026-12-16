module

public import ThreeBody.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A closed first-order system for relative geometry, valid even during alignments.
Rows 0,1 are the two position differences; 2,3 their velocity differences.
G is their Gram matrix. Its entries do not depend on a choice of spatial axes. -/
@[expose] public section
noncomputable section
namespace ThreeBody

abbrev Four := Fin 4
abbrev Table := Four → Four → ℝ

def relative (p v : Triple) : Four → V3 :=
  ![p 1-p 0, p 2-p 0, v 1-v 0, v 2-v 0]

def table (p v : Triple) : Table :=
  fun i j => dot (relative p v i) (relative p v j)

-- A way to initialize all ten symmetric entries without a normal to the plane.
-- The three radial products fix a·v + b·u; skew records their difference.
structure Scalars where
  squaredLengths : Sides
  radialProducts : Sides
  squaredSpeeds : Sides
  skew : ℝ

def scalars (p v : Triple) : Scalars :=
  let a := p 1 - p 0
  let b := p 2 - p 0
  let u := v 1 - v 0
  let w := v 2 - v 0
  ⟨rates a b a b, rates a b u w, rates u w u w, dot a w - dot b u⟩

def Scalars.toTable (s : Scalars) : Table :=
  let q := s.squaredLengths
  let r := s.radialProducts
  let v := s.squaredSpeeds
  let ab := (q.r01 + q.r02 - q.r12) / 2
  let uw := (v.r01 + v.r02 - v.r12) / 2
  let aw := (r.r01 + r.r02 - r.r12 + s.skew) / 2
  let bu := (r.r01 + r.r02 - r.r12 - s.skew) / 2
  ![![q.r01, ab, r.r01, aw], ![ab, q.r02, bu, r.r02],
    ![r.r01, bu, v.r01, uw], ![aw, r.r02, uw, v.r02]]

theorem scalars_toTable (p v : Triple) : (scalars p v).toTable = table p v := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Scalars.toTable, scalars, table, rates, relative, dot, Fin.sum_univ_three] <;> ring

def distances (g : Table) : Sides :=
  ⟨Real.sqrt (g 0 0), Real.sqrt (g 1 1), Real.sqrt (g 0 0 + g 1 1 - 2*g 0 1)⟩

theorem read_distances (p v : Triple) :
    distances (table p v) =
      ⟨separation (p 0) (p 1), separation (p 0) (p 2), separation (p 1) (p 2)⟩ := by
  simp only [distances, table, ← edge_length, length3]
  congr 2
  simp [relative, dot, Fin.sum_univ_three]
  ring

-- If Y lists the four relative vectors, Newton's equations give Y' = A(G) Y.
def coeff (m : Body → ℝ) (g : Table) : Table :=
  let r := distances g
  let a := (r.r01 ^ 3)⁻¹
  let b := (r.r02 ^ 3)⁻¹
  let c := (r.r12 ^ 3)⁻¹
  ![![0, 0, 1, 0], ![0, 0, 0, 1],
    ![-((m 0 + m 1)*a + m 2*c), m 2*(c-b), 0, 0],
    ![m 1*(c-a), -((m 0 + m 2)*b + m 1*c), 0, 0]]

-- G' = A(G) G + G A(G)ᵀ. Only masses and the current G enter this expression.
def tableRate (m : Body → ℝ) (g : Table) : Table :=
  fun i j => ∑ k, (coeff m g i k * g k j + coeff m g j k * g i k)

variable {m : Body → ℝ} {T : Set ℝ} {x w : Path 3} {t : ℝ}

theorem Solves.relative_deriv (h : Solves m T x w) (ht : t ∈ T) (i : Four) (k : Fin 3) :
    HasDerivAt (fun s => relative (x s) (w s) i k)
      (∑ l, coeff m (table (x t) (w t)) i l * relative (x t) (w t) l k) t := by
  simp only [coeff, read_distances, Fin.sum_univ_four]
  fin_cases i
  · simpa [relative] using h.edge_velocity ht 0 1 k
  · simpa [relative] using h.edge_velocity ht 0 2 k
  · apply ((h.gravity t ht 1 k).fun_sub (h.gravity t ht 0 k)).congr_deriv
    simp [accel, relative, Fin.sum_univ_three]
    rw [separation_symm (x t 1) (x t 0)]
    ring
  · apply ((h.gravity t ht 2 k).fun_sub (h.gravity t ht 0 k)).congr_deriv
    simp [accel, relative, Fin.sum_univ_three]
    rw [separation_symm (x t 2) (x t 0), separation_symm (x t 2) (x t 1)]
    ring

theorem Solves.table_deriv (h : Solves m T x w) (ht : t ∈ T) (i j : Four) :
    HasDerivAt (fun s => table (x s) (w s) i j) (tableRate m (table (x t) (w t)) i j) t := by
  apply (dot_deriv (p := fun s => relative (x s) (w s) i)
    (q := fun s => relative (x s) (w s) j)
    (u := fun k => ∑ l, coeff m (table (x t) (w t)) i l * relative (x t) (w t) l k)
    (v := fun k => ∑ l, coeff m (table (x t) (w t)) j l * relative (x t) (w t) l k)
    (h.relative_deriv ht i) (h.relative_deriv ht j)).congr_deriv
  simp only [tableRate, table, dot, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

end ThreeBody
