module

public import ThreeBody.SpatialRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Collect equal monomials before evaluating. The same finite table
works at every future time, subject to the requested absolute width. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Escape.Coupling.Deform Finset Set

namespace Poly

def slot (j k : ℕ) : Poly → ℂ
  | term r s => if r = j ∧ s = k then 1 else 0
  | add x y => x.slot j k + y.slot j k
  | scale c x => c * x.slot j k

def read (p : Poly) (n : ℕ) (u s : ℂ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (j+1), p.slot j k * (s^k / u^j)

variable {F : Subfield ℂ} {n m : ℕ} {p : Poly}

theorem Good.widen (hp : p.Good F 0 n) (h : n ≤ m) : p.Good F 0 m := by
  induction p with
  | term => exact ⟨hp.1.trans h,hp.2⟩
  | add _ _ a b => exact ⟨a hp.1,b hp.2⟩
  | scale _ _ a => exact ⟨hp.1,a hp.2⟩

theorem Good.slot_mem (hp : p.Good F 0 n) (j k : ℕ) : p.slot j k ∈ F := by
  induction p with
  | term => simp only [slot]; split <;> simp
  | add _ _ a b => exact F.add_mem (a hp.1) (b hp.2)
  | scale _ _ a => exact F.mul_mem hp.1 (a hp.2)

theorem Good.collect {d : ℕ} (hp : p.Good F d n) (t : ℝ) : p.read n (U t) (S t) = p.eval t := by
  induction p with
  | term r s =>
    simp only [Good] at hp
    have hr : r < n+1 := by omega
    have hs : s < r+1 := by omega
    unfold read
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [slot,hs,eval,atom]
    · intro j _ hj
      simp [slot,Ne.symm hj]
  | add x y a b =>
    rw [eval]
    dsimp only
    rw [← a hp.1,← b hp.2]
    simp only [read,slot,add_mul,sum_add_distrib]
  | scale c x a =>
    simp only [eval,← a hp.2,read,slot,mul_sum,mul_assoc]

end Poly

namespace Input
variable (a : Input)

-- The free term stays exact, even for the empty truncation.
def polynomial (n : ℕ) (i : Body) (k : Fin 3) :=
  let x := a.table (n-1)
  (Poly.C (a.p i k)).add (Poly.total (fun l =>
    ((x l i k).sub (Poly.C (if l = 0 then ↑(a.p i k) else 0))).scale
      (l.factorial:ℂ)⁻¹) n)

def sample (n : ℕ) (t : ℝ) : Triple :=
  let u := U t
  let s := S t
  fun i k => (u * (a.polynomial n i k).read (n-1) u s).re

def predict (n : ℕ) (t : ℝ) (i j : Body) :=
  separation (a.sample n t i) (a.sample n t j)

end Input

namespace Admits
variable {a : Input} {R t : ℝ} (h : Admits a R)
include h

theorem polynomial (n : ℕ) (i : Body) (k : Fin 3) :
    Poly.Rep a.field 0 (n-1) (a.polynomial n i k) (fun t =>
      ↑(a.p i k) + axis i k (trunc (a.displacement t) 1 n) / U t) := by
  let x := a.table (n-1)
  let seed := fun l : ℕ => if l = 0 then (a.p i k:ℂ) else 0
  let row := fun l => ((x l i k).sub (Poly.C (seed l))).scale (l.factorial:ℂ)⁻¹
  let u := fun l t => axis i k (coeff (a.displacement t) l) / U t
  have term (l : ℕ) (hl : l < n) : Poly.Rep a.field 0 (n-1) (row l) (u l) := by
    have b := (h.generated (n-1) i k).rep l (by omega)
    have bx : Poly.Rep a.field 0 (n-1) (x l i k) (jet (a.coord i k) l) :=
      ⟨b.good.widen (by omega),b.eq⟩
    have c : seed l ∈ a.field := by
      unfold seed; split
      · exact a.position_mem i k
      · exact a.field.zero_mem
    apply ((bx.sub (Poly.Rep.const _ c)).scale _
      (a.field.inv_mem (natCast_mem _ l.factorial))).congr
    intro t ht
    rw [h.coord_jet i k ht]
    simp only [u,seed,coeff,map_smul,smul_eq_mul,add_sub_cancel_left,mul_div_assoc]
  apply ((Poly.Rep.const _ (a.position_mem i k)).add (Poly.Rep.total n term)).congr
  intro t _
  simp [u,trunc,map_sum,sum_div]

theorem coefficients (n : ℕ) (i : Body) (k : Fin 3) (j l : ℕ) :
    (a.polynomial n i k).slot j l ∈ a.field :=
  (h.polynomial n i k).good.slot_mem j l

theorem sample_eq (n : ℕ) (ht : 0 ≤ t) : a.sample n t = a.approx t n := by
  funext i k
  have b := h.polynomial n i k
  simp only [Input.sample,b.good.collect t,b.eq t ht,mul_add,mul_div_cancel₀ _ (nz ht)]
  simp only [Input.approx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,part,U,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  rfl

theorem finite_query {x v : Path 3} (ht : 0 ≤ t)
    (s : Solves a.m (Icc 0 t) x v) (hx : x 0 = a.p) (hv : v 0 = a.v)
    (p k : ℕ) (budget : R*t ≤ 2^k) (i j : Body) :
    2*|separation (x t i) (x t j)-a.predict (p+k) t i j| ≤ 1/2^p := by
  rw [Input.predict,h.sample_eq _ ht]
  exact h.query ht s hx hv p k budget i j

end Admits
end ThreeBody.Spatial
