module
public import ThreeBody.FlybyWeights
public import ThreeBody.SpatialReadout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compile a Picard round into power-log arithmetic. The exponents
are bounded before collecting terms. No initial length radicals needed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape.Coupling

def sumRow (f : Fin 3 → Poly) := ((f 0).add (f 1)).add (f 2)

def inverseRow (B : ℝ) (S : Poly) : ℕ → Poly
  | 0 => Poly.C (↑(1/B : ℝ))
  | m+1 =>
    let y := inverseRow B S m
    (y.mul ((Poly.C 3).sub (S.mul (y.mul y)))).scale (1/2)

def edgeRow (x : Frame) (i j : Body) (k : Fin 3) := (x j k).sub (x i k)

def weightRow (B : ℝ) (m : ℕ) (x : Frame) (i j : Body) :=
  let s := sumRow fun k => let u := edgeRow x i j k; u.mul u
  let y := inverseRow B s m
  (y.mul y).mul y

def forceRow (a : Input) (B : ℝ) (m : ℕ) (x : Frame) (i k : Body) :=
  sumRow fun j => if i = j then Poly.C 0 else
    ((edgeRow x i j k).scale (a.m j)).mul (weightRow B m x i j)

def inverseDegree (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => let l := inverseDegree d m; l + (d+d+(l+l))

def forceDegree (d m : ℕ) :=
  let l := inverseDegree d m
  d+(l+l+l)

-- Any coefficient field containing just the inputs and B suffices.
structure Contains (F : Subfield ℂ) (a : Input) (B : ℝ) : Prop where
  upper : (B:ℂ) ∈ F
  mass : ∀ i, (a.m i:ℂ) ∈ F
  pos : ∀ i k, (a.p i k:ℂ) ∈ F
  vel : ∀ i k, (a.v i k:ℂ) ∈ F

variable {F : Subfield ℂ} {a : Input} {B : ℝ} {x : Frame} {d : ℕ} {p : ℝ → Triple}

def ModelsFrame (F : Subfield ℂ) (d : ℕ) (x : Frame) (p : ℝ → Triple) :=
  ∀ i k, Poly.Rep F 0 d (x i k) (fun t => ↑(p t i k))

theorem sum_rep {q : Fin 3 → Poly} {f : Fin 3 → ℝ → ℝ}
    (h : ∀ k, Poly.Rep F 0 d (q k) (fun t => ↑(f k t))) :
    Poly.Rep F 0 d (sumRow q) (fun t => ↑(∑ k, f k t)) := by
  exact (((h 0).add (h 1)).add (h 2)).congr fun _ _ => by simp [Fin.sum_univ_three]

theorem inverse_rep {q : Poly} {s : ℝ → ℝ} (b : (B:ℂ) ∈ F)
    (h : Poly.Rep F 0 (d+d) q (fun t => ↑(s t))) (m : ℕ) :
    Poly.Rep F 0 (inverseDegree d m) (inverseRow B q m) (fun t => ↑(rootInv B (s t) m)) := by
  induction m with
  | zero => exact Poly.Rep.const _ (by push_cast; exact F.div_mem F.one_mem b)
  | succ m ih =>
    have v := (Poly.Rep.const 3 (by simp : (3:ℂ) ∈ F)).sub (h.mul (ih.mul ih rfl) rfl)
    apply ((ih.mul v rfl).scale (1/2) (by simp)).congr
    intro t _
    simp only [rootInv]
    push_cast
    ring

namespace ModelsFrame
variable (h : ModelsFrame F d x p)
include h

theorem edge (i j k : Body) :
    Poly.Rep F 0 d (edgeRow x i j k) (fun t => ↑(p t j k-p t i k)) :=
  ((h j k).sub (h i k)).congr fun _ _ => (Complex.ofReal_sub _ _).symm

theorem squared (i j : Body) : Poly.Rep F 0 (d+d)
      (sumRow fun k => let u := edgeRow x i j k; u.mul u)
      (fun t => ↑(separation (p t i) (p t j)^2)) := by
    have sqr (t : ℝ) : separation (p t i) (p t j)^2 = ∑ k, (p t j k-p t i k)^2 :=
      Real.sq_sqrt (by positivity)
    simp only [sqr]
    apply sum_rep (f:=fun k t => (p t j k-p t i k)^2)
    intro k
    exact ((h.edge i j k).mul (h.edge i j k) rfl).congr fun _ _ => by simp [sq]

theorem weights (b : (B:ℂ) ∈ F) (m : ℕ) (i j : Body) :
    let l := inverseDegree d m
    Poly.Rep F 0 (l+l+l) (weightRow B m x i j) (fun t => ↑(weight B m (p t) i j)) := by
  have y := inverse_rep b (h.squared i j) m
  exact ((y.mul y rfl).mul y rfl).congr fun _ _ => by simp [weight,pow_succ]

theorem forces (c : Contains F a B) (m : ℕ) (i k : Body) :
    Poly.Rep F 0 (forceDegree d m) (forceRow a B m x i k)
      (fun t => ↑(Cert.Plan.weighted a (p t) (weight B m (p t)) i k)) := by
  apply sum_rep (f:=fun j t => if i = j then 0 else
    a.m j*(p t j k-p t i k)*weight B m (p t) i j)
  intro j
  by_cases ij : i = j
  · simp only [ite_eq_left ij,Complex.ofReal_zero]
    exact Poly.Rep.const _ F.zero_mem
  simp only [ite_eq_right ij]
  exact (((h.edge i j k).scale _ (c.mass j)).mul (h.weights c.upper m i j) rfl).congr
    fun _ _ => by push_cast; rfl

end ModelsFrame
end ThreeBody.Spatial.Flyby
