module

public import ThreeBody.JetMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-75. Bound the dilated residuals *before* exploiting cancellation.
All products have fixed arity. Only undifferentiated expressions need
a first-jet bound, even in the backward transport test. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Reference
open BlockArc BlockCheck Chart Form Form.Near MvPolynomial

def invSize (B : ℝ) := Form.cross (multSize B) (adjSize B)
def odeSize (rate B : ℝ) := Form.cross 1 (force B) + rate * B
def transportSize (rate B : ℝ) := rate * invSize B + many Coord (Form.cross (invSize B) (jacSize B))
def diagonalSize (B : ℝ) := 1 + many Coord (Form.cross B (invSize B))

structure Control (d : P →+* P) (f : Jets) (q : Query) (i : ℕ) (B : ℝ) : Prop where
  constants : ∀ r : ℝ, d (C r) = C r
  diff : ∀ p, mass (d (pderiv src p)) ≤ jet (d p)
  size : 3 ≤ B
  masses : ∀ j, |(q.m j:ℝ)| ≤ B
  initial : ∀ l, jet (d (f.a l)) ≤ B
  state : ∀ l, jet (d (f.z i l)) ≤ B
  tangent : ∀ l b, jet (d (f.U src i l b)) ≤ B

namespace Control
variable {d : P →+* P} {f : Jets} {q : Query} {i : ℕ} {B : ℝ} (h : Control d f q i B)
include h

theorem rational (r : ℚ) : d (rat r) = rat r := h.constants _

theorem sign : Near 0 1 (d (rat q.σ)) (d (rat q.σ)) := by
  apply Near.same le_rfl
  rw [h.rational, jet_rat]
  unfold Query.σ
  split <;> simp

theorem inv (l b : Coord) :
    Near 0 (invSize B) (d (f.inverse i l b)) (d (f.inverse i l b)) := by
  have one : 1 ≤ B := by linarith [h.size]
  have eq := (JetMap.of_hom d).inv (v := f.a) (z := f.z i) (M := f.U src i)
    (u := d ∘ f.a) (w := d ∘ f.z i) (N := (f.U src i).map d)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) l b
  rw [Jets.inverse, eq]
  exact (Near.multiplier le_rfl (fun j => Near.same le_rfl (h.initial j))
    (fun j => Near.same le_rfl (h.state j))).mul
      (Near.adj le_rfl one (fun k j => Near.same le_rfl (h.tangent k j)) l b)

theorem jac (l b : Coord) :
    Near 0 (jacSize B) (d (f.A q i l b)) (d (f.A q i l b)) := by
  have map := JetMap.of_hom d
  have eq := map.direction (m := rat ∘ q.m) (μ := rat ∘ q.m)
    (z := f.z i) (w := d ∘ f.z i) (v := Pi.single b 1) (u := Pi.single b 1)
    (fun j => h.rational (q.m j)) (fun _ => rfl) (map.basis b) l
  rw [Jets.A, Matrix.of_apply, map_mul, eq]
  exact h.sign.mul (Near.derivative_bound le_rfl h.size
    (fun j => (jet_rat _).le.trans (h.masses j)) (fun j => Near.same le_rfl (h.state j)) l b)

theorem derivative (r : ℚ) (p : P) {A : ℝ} (hp : jet (d p) ≤ A) :
    mass (d (rat r * pderiv src p)) ≤ |(r:ℝ)| * A := by
  rw [map_mul, h.rational]
  exact (mass_mul _ _).trans (mul_le_mul ((value_le _).trans (jet_rat r).le)
    ((h.diff _).trans hp) (mass_nonneg _) (abs_nonneg _))

theorem ode (r : ℚ) (l : Coord) :
    mass (d (rat q.σ * field (rat ∘ q.m) (f.z i) l - rat r * pderiv src (f.z i l))) ≤
      odeSize |(r:ℝ)| B := by
  rw [map_sub]
  refine (mass_sub _ _).trans (add_le_add ?_ (h.derivative r _ (h.state l)))
  have eq := (JetMap.of_hom d).rhs (m := rat ∘ q.m) (μ := rat ∘ q.m)
    (z := f.z i) (w := d ∘ f.z i) (fun j => h.rational (q.m j)) (fun _ => rfl) l
  rw [map_mul, eq]
  exact (value_le _).trans (h.sign.mul (Near.field_bound le_rfl (by linarith [h.size])
    (fun j => (jet_rat _).le.trans (h.masses j)) (fun j => Near.same le_rfl (h.state j)) l)).left

theorem back (r : ℚ) (l b : Coord) :
    mass (d (f.transportError q r i l b)) ≤ transportSize |(r:ℝ)| B := by
  rw [Jets.transportError, map_add, map_sum]
  refine (mass_add _ _).trans (add_le_add (h.derivative r _ (h.inv l b).left) ?_)
  simp only [map_mul]
  exact (value_le _).trans (Near.sum fun j => (h.inv l j).mul (h.jac j b)).left

theorem diag (l b : Coord) : mass (d (f.diagonal i l b)) ≤ diagonalSize B := by
  have eq : f.K src i i = f.U src i * f.inverse i := rfl
  rw [Jets.diagonal, eq, Matrix.mul_apply, map_sub, map_sum]
  refine (mass_sub _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  · simp only [map_mul]
    exact (value_le _).trans (Near.sum fun j =>
      (Near.same le_rfl (h.tangent l j)).mul (h.inv j b)).left

end Control
end ThreeBody.BlockLearn.Reference
