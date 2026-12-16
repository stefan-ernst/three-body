module

public import ThreeBody.SpatialPrediction
public import ThreeBody.SpatialJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial pair lengths and forces over the field of launch data.
The only radicals in the construction are initial pair lengths. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Escape.Coupling.Deform Filter Topology

abbrev Frame := Body → Fin 3 → Poly
abbrev Table3 := ℕ → Frame
def component (x : Table3) (i : Body) (k : Fin 3) : Jets := fun n => x n i k
def differences (x : Table3) (i j : Body) (k : Fin 3) :=
  (component x j k).sub (component x i k)

def combine (f : Fin 3 → Jets) := ((f 0).add (f 1)).add (f 2)
def squares (x : Table3) (i j : Body) :=
  combine fun k => let u := differences x i j k; u.mul u

namespace Input
variable (a : Input)

def len (i j : Body) : ℂ := ↑(separation (a.p i) (a.p j))
def field : Subfield ℂ := Subfield.closure {c |
  (∃ i, c = ↑(a.m i)) ∨ (∃ i k, c = ↑(a.p i k)) ∨
  (∃ i k, c = ↑(a.v i k)) ∨ (∃ i j, c = a.len i j)}

theorem mass_mem (i : Body) : (a.m i:ℂ) ∈ a.field :=
  Subfield.subset_closure (.inl ⟨i,rfl⟩)
theorem position_mem (i : Body) (k : Fin 3) : (a.p i k:ℂ) ∈ a.field :=
  Subfield.subset_closure (.inr (.inl ⟨i,k,rfl⟩))
theorem delta_mem (i : Body) (k : Fin 3) : a.delta i k ∈ a.field := by
  have hv : (a.v i k:ℂ) ∈ a.field :=
    Subfield.subset_closure (.inr (.inr (.inl ⟨i,k,rfl⟩)))
  simp only [delta,lift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact a.field.sub_mem hv (a.field.mul_mem (by simp) (a.position_mem i k))
theorem len_mem (i j : Body) : a.len i j ∈ a.field :=
  Subfield.subset_closure (.inr (.inr (.inr ⟨i,j,rfl⟩)))

def lengths (x : Table3) (n : ℕ) (i j : Body) :=
  (squares x i j).power (a.len i j ^ 2) 2⁻¹ (a.len i j) n

def weights (x : Table3) (n : ℕ) (i j : Body) :=
  (squares x i j).power (a.len i j ^ 2) (-(2⁻¹ * 3)) (a.len i j ^ 3)⁻¹ n

def forces (x : Table3) (n : ℕ) (i : Body) (k : Fin 3) :=
  combine fun j => if i = j then Jets.const 0 else
    ((Jets.const (a.m j)).mul (differences x i j k)).mul (a.weights x n i j)

-- Semantic objects, used only in specifications.
def Y (t : ℝ) (z : ℂ) := a.pos (a.correction z) t
def coord (i : Body) (k : Fin 3) : Scalar := fun t z => a.Y t z i k
def forceCoord (i : Body) (k : Fin 3) : Scalar := fun t z => a.force (a.Y t z) i k
def Represents (n : ℕ) (x : Table3) :=
  ∀ i k, Models a.field n (component x i k) (a.coord i k)

end Input

variable {a : Input} {R t : ℝ} {n : ℕ} {x : Table3} {i j : Body}

private theorem combined {F : Subfield ℂ} {p : Fin 3 → Jets} {f : Fin 3 → Scalar}
    (h : ∀ k, Models F n (p k) (f k)) :
    Models F n (combine p) (fun t z => ∑ k, f k t z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem Input.Represents.edge (b : a.Represents n x) (i j : Body) (k : Fin 3) :
    Models a.field n (differences x i j k) (fun t z => edge (a.Y t z) i j k) :=
  (b j k).sub (b i k)

theorem Input.Represents.square (b : a.Represents n x) (i j : Body) :
    Models a.field n (squares x i j) (fun t z => quad (a.Y t z) i j) := by
  unfold squares quad
  simp only [sq]
  apply combined
  exact fun k => (b.edge i j k).mul (b.edge i j k)

namespace Admits
variable (h : Admits a R)
include h

theorem free (ht : 0 ≤ t) : a.Y t 0 = lift a.p := by
  have e : prim (a.correction 0) t = prim (fun _ => (0:State)) t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    rw [h.fixed (mem_of_mem_nhds zero_mem) hs.1]
    simp [Input.step,Input.pull,prim]
  rw [Input.Y,Input.pos,e]
  simp [prim]

theorem initial_square (ht : 0 ≤ t) (i j : Body) : quad (a.Y t 0) i j = a.len i j ^ 2 := by
  rw [h.free ht,Input.len,← realRoot,root,Complex.sqrt,← Complex.cpow_nat_mul]
  norm_num

theorem slit (ij : i ≠ j) : a.len i j ^ 2 ∈ Complex.slitPlane := by
  have hr := h.radius
  rw [← h.initial_square le_rfl,h.free le_rfl]
  exact Complex.mem_slitPlane_iff.mpr (.inl (lt_of_lt_of_le (by positivity)
    (h.safe (by rw [sub_self,norm_zero]; positivity) ij).1))

theorem pair (b : a.Represents n x) (ij : i ≠ j) :
    Models a.field n (a.lengths x n i j) (fun t z => root (a.Y t z) i j) := by
  apply (b.square i j).power (a.field.pow_mem (a.len_mem i j) 2)
    (a.field.inv_mem (by simp)) (a.len_mem i j) (fun _ ht => h.initial_square ht i j) (h.slit ij)
  rw [← h.initial_square le_rfl,h.free le_rfl]
  exact realRoot _ _ _

omit h in
private theorem inverse_cube (q : ℂ) : q ^ (-(2⁻¹ * 3):ℂ) = (Complex.sqrt q ^ 3)⁻¹ := by
  rw [Complex.cpow_neg,Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

theorem weight (b : a.Represents n x) (ij : i ≠ j) :
    Models a.field n (a.weights x n i j) (fun t z => (root (a.Y t z) i j ^ 3)⁻¹) := by
  have c : (-(2⁻¹ * 3):ℂ) ∈ a.field :=
    a.field.neg_mem (a.field.mul_mem (a.field.inv_mem (by simp)) (by simp))
  have u := (b.square i j).power (a.field.pow_mem (a.len_mem i j) 2) c
    (a.field.inv_mem (a.field.pow_mem (a.len_mem i j) 3)) (fun _ ht => h.initial_square ht i j)
    (h.slit ij) (by rw [inverse_cube,← h.initial_square le_rfl,h.free le_rfl];
                    change (root (lift a.p) i j ^ 3)⁻¹ = _; rw [realRoot]; rfl)
  simpa only [inverse_cube,root,Input.weights] using u

theorem force_model (b : a.Represents n x) (i : Body) (k : Fin 3) :
    Models a.field n (a.forces x n i k) (a.forceCoord i k) := by
  unfold Input.forces Input.forceCoord Input.force
  apply combined
  intro j
  by_cases ij : i = j
  · simp only [ite_eq_left ij]; exact Models.const 0 a.field.zero_mem
  simp only [ite_eq_right ij,div_eq_mul_inv]
  exact ((Models.const _ (a.mass_mem j)).mul (b.edge i j k)).mul (h.weight b ij)

end Admits
end ThreeBody.Spatial
