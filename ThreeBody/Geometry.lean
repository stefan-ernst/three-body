module

public import ThreeBody
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Reconstruction for a labeled triangle in an arbitrary 3D orientation.
Use edges a = x₁ - x₀, b = x₂ - x₀ and relative velocities u, v in the same order.
The squared norm of n = a × b is four times the squared area. -/

@[expose] public section
noncomputable section
namespace ThreeBody

abbrev V3 := Vec 3
abbrev Triple := Body → V3

def dot (a b : V3) : ℝ := ∑ k, a k * b k
def cross (a b : V3) : V3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def length3 (a : V3) := Real.sqrt (dot a a)
def unit (a : V3) : V3 := (length3 a)⁻¹ • a

theorem dot_nonneg (a : V3) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem length_sq (a : V3) : length3 a ^ 2 = dot a a := Real.sq_sqrt (dot_nonneg a)

theorem edge_length (p q : V3) : length3 (q - p) = separation p q := by
  simp [length3, dot, separation, sq]

theorem gram (a b : V3) :
    dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
  simp [dot, cross, Fin.sum_univ_three]
  ring

theorem first_pos {a b : V3} (h : 0 < dot (cross a b) (cross a b)) : 0 < dot a a := by
  rw [gram] at h
  by_contra! h'
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h' (dot_nonneg b)))
    (lt_of_le_of_lt (sq_nonneg (dot a b)) (sub_pos.mp h))

-- The same ordering is used for lengths and for the three products r * dr/dt.
structure Sides where
  r01 : ℝ
  r02 : ℝ
  r12 : ℝ

def sides (a b : V3) : Sides := ⟨length3 a, length3 b, length3 (b-a)⟩
def rates (a b u v : V3) : Sides := ⟨dot a u, dot b v, dot (b-a) (v-u)⟩

-- Two perpendicular unit directions encode the orientation, including in-plane roll.
def recoverEdges (s : Sides) (heading normal : V3) : V3 × V3 :=
  let a := s.r01 • heading
  let ab := (s.r01^2 + s.r02^2 - s.r12^2) / 2
  let n := Real.sqrt (s.r01^2 * s.r02^2 - ab^2) • normal
  (a, fun k => (ab * a k + cross n a k) / s.r01^2)

theorem recover_edges {a b : V3} (hn : 0 < dot (cross a b) (cross a b)) :
    recoverEdges (sides a b) (unit a) (unit (cross a b)) = (a, b) := by
  have restore (x : V3) (hx : 0 < dot x x) : length3 x • unit x = x := by
    exact smul_inv_smul₀ (Real.sqrt_pos.mpr hx).ne' x
  have ab : (dot a a + dot b b - dot (b-a) (b-a)) / 2 = dot a b := by
    simp [dot, Fin.sum_univ_three]
    ring
  simp only [recoverEdges, sides, length_sq, ab, ← gram, restore a (first_pos hn)]
  rw [show Real.sqrt (dot (cross a b) (cross a b)) = length3 (cross a b) from rfl,
      restore _ hn]
  congr 1
  funext k
  apply (div_eq_iff (first_pos hn).ne').2
  fin_cases k <;> simp [cross, dot, Fin.sum_univ_three] <;> ring

def weighted (m : Body → ℝ) (x : Triple) : V3 := fun k => ∑ i, m i * x i k
def angular (m : Body → ℝ) (x w : Triple) : V3 := weighted m fun i => cross (x i) (w i)

-- This equals total mass times angular momentum about the center of mass.
def spin (A B C : ℝ) (a b u v : V3) : V3 :=
  A • cross a u + B • cross b v + C • cross (b-a) (v-u)

theorem spin_identity (m : Body → ℝ) (x w : Triple) :
    spin (m 0*m 1) (m 0*m 2) (m 1*m 2) (x 1-x 0) (x 2-x 0) (w 1-w 0) (w 2-w 0) =
      (∑ i, m i) • angular m x w - cross (weighted m x) (weighted m w) := by
  funext k
  fin_cases k <;> simp [spin, angular, weighted, cross, Fin.sum_univ_three] <;> ring

-- Coordinates in the dual basis to (a, b, a × b).
def fromDots (a b : V3) (ax bx nx : ℝ) : V3 :=
  let n := cross a b
  fun k => (ax * cross b n k + bx * cross n a k + nx * n k) / dot n n

theorem fromDots_correct {a b : V3} (hn : 0 < dot (cross a b) (cross a b)) (x : V3) :
    fromDots a b (dot a x) (dot b x) (dot (cross a b) x) = x := by
  funext k
  apply (div_eq_iff hn.ne').2
  fin_cases k <;> simp [cross, dot, Fin.sum_univ_three] <;> ring

-- r01 + r02 - r12 gives a·v + b·u. The normal component of spin
-- separates these two terms; its other components give n·u and n·v.
def mixed (A B C : ℝ) (a b : V3) (r : Sides) (L : V3) : ℝ :=
  let I := A * dot a a + B * dot b b + C * dot (b-a) (b-a)
  let h := r.r01 + r.r02 - r.r12
  (dot (cross a b) L + A * dot a b * r.r01
    - B * (dot a b * r.r02 - dot b b * h)
    - C * ((dot a b - dot a a) * r.r02 - (dot b b - dot a b) * (h - r.r01))) / I

def recoverVel (A B C : ℝ) (a b : V3) (r : Sides) (L : V3) : V3 × V3 :=
  let D := A*B + A*C + B*C
  let h := r.r01 + r.r02 - r.r12
  let bu := mixed A B C a b r L
  let nu := (C * dot a L - (B+C) * dot b L) / D
  let nv := ((A+C) * dot a L - C * dot b L) / D
  (fromDots a b r.r01 bu nu, fromDots a b (h-bu) r.r02 nv)

theorem recover_vel {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {a b : V3} (hn : 0 < dot (cross a b) (cross a b)) (u v : V3) :
    recoverVel A B C a b (rates a b u v) (spin A B C a b u v) = (u, v) := by
  have hI := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hA (first_pos hn)) (mul_nonneg hB.le (dot_nonneg b)))
    (mul_nonneg hC.le (dot_nonneg (b-a)))
  have hD := add_pos (add_pos (mul_pos hA hB) (mul_pos hA hC)) (mul_pos hB hC)
  have h : dot a u + dot b v - dot (b-a) (v-u) = dot a v + dot b u := by
    simp [dot, Fin.sum_univ_three]
    ring
  have hu : mixed A B C a b (rates a b u v) (spin A B C a b u v) = dot b u := by
    apply (div_eq_iff hI.ne').2
    simp only [rates, h]
    simp [spin, dot, cross, Fin.sum_univ_three]
    ring
  simp only [recoverVel, hu]
  simp only [rates, h, add_sub_cancel_right]
  congr 1
  · apply Eq.trans _ (fromDots_correct hn u)
    congr 1
    apply (div_eq_iff hD.ne').2
    simp [spin, dot, cross, Fin.sum_univ_three]
    ring
  · apply Eq.trans _ (fromDots_correct hn v)
    congr 1
    apply (div_eq_iff hD.ne').2
    simp [spin, dot, cross, Fin.sum_univ_three]
    ring

-- Restore the common translation (or common velocity) from the weighted sum.
def anchor (m : Body → ℝ) (total a b : V3) : Triple :=
  let p : V3 := fun k => (total k - m 1 * a k - m 2 * b k) / (m 0 + m 1 + m 2)
  ![p, p+a, p+b]

theorem anchor_correct {m : Body → ℝ} (hm : ∀ i, 0 < m i) (x : Triple) :
    anchor m (weighted m x) (x 1-x 0) (x 2-x 0) = x := by
  have h := (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
  have h0 : (fun k => (weighted m x k - m 1 * (x 1-x 0) k - m 2 * (x 2-x 0) k)
      / (m 0 + m 1 + m 2)) = x 0 := by
    funext k
    apply (div_eq_iff h).2
    simp [weighted, Fin.sum_univ_three]
    ring
  simp only [anchor, h0, add_sub_cancel]
  funext i
  fin_cases i <;> simp

structure Observation where
  lengths : Sides
  radial : Sides
  heading : V3
  normal : V3
  massPosition : V3
  momentum : V3
  angularMomentum : V3

def observe (m : Body → ℝ) (x w : Triple) : Observation :=
  let a := x 1-x 0
  let b := x 2-x 0
  ⟨sides a b, rates a b (w 1-w 0) (w 2-w 0), unit a, unit (cross a b),
    weighted m x, weighted m w, angular m x w⟩

def reconstruct (m : Body → ℝ) (o : Observation) : Triple × Triple :=
  let e := recoverEdges o.lengths o.heading o.normal
  let L := (∑ i, m i) • o.angularMomentum - cross o.massPosition o.momentum
  let w := recoverVel (m 0*m 1) (m 0*m 2) (m 1*m 2) e.1 e.2 o.radial L
  (anchor m o.massPosition e.1 e.2, anchor m o.momentum w.1 w.2)

def Noncollinear (x : Triple) : Prop :=
  let n := cross (x 1-x 0) (x 2-x 0)
  0 < dot n n

theorem reconstruct_observe {m : Body → ℝ} (hm : ∀ i, 0 < m i) {x : Triple}
    (hn : Noncollinear x) (w : Triple) : reconstruct m (observe m x w) = (x, w) := by
  unfold Noncollinear at hn
  simp only [reconstruct, observe, recover_edges hn, ← spin_identity,
    recover_vel (mul_pos (hm 0) (hm 1)) (mul_pos (hm 0) (hm 2)) (mul_pos (hm 1) (hm 2)) hn,
    anchor_correct hm]

end ThreeBody
