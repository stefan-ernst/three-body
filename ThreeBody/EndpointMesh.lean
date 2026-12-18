module

public import ThreeBody.EndpointConstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R20a §4. Public constant-feature trials on a uniform rational mesh.
All cubes, including the ones far from the true orbit, are specified
by two integers. The proof can take a very fine mesh. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck EndpointForms
open BlockLearn (ulp ulp_pos)

namespace Mesh

abbrev Sites (N : ℕ) := Physical → Set.Icc (-(N:ℤ)) (N:ℤ)
def count (N : ℕ) := Fintype.card (Sites N) - 1

def numbering (N : ℕ) : Sites N ≃ Fin (count N+1) := by
  have h : 0 < Fintype.card (Sites N) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,by simp⟩⟩
  exact Fintype.equivFinOfCardEq (by unfold count; omega)

def tile (N l : ℕ) (i : Fin (count N+1)) : Tile where
  center k := (2 * (((numbering N).symm i k).val : ℚ) + 1) / 2^l
  radius := 1 / 2^l
  nonneg := by positivity

theorem cover {N l : ℕ} {x : State} (bound : ‖x‖ * 2^l ≤ (N:ℝ)) :
    ∃ i, (tile N l i).contains x := by
  let v (k) := 2^l * x k / 2
  have mem (k) : ⌊v k⌋ ∈ Set.Icc (-(N:ℤ)) (N:ℤ) := by
    have a := (mul_le_mul_of_nonneg_right (norm_le_pi_norm x k)
      (by positivity : (0:ℝ) ≤ 2^l)).trans bound
    rw [Real.norm_eq_abs,← abs_of_pos (by positivity : (0:ℝ) < 2^l),← abs_mul] at a
    obtain ⟨lo,hi⟩ := abs_le.mp a
    have e : -(N:ℝ) ≤ v k ∧ v k ≤ (N:ℝ) := by
      unfold v
      constructor <;> linarith
    exact ⟨Int.le_floor.mpr (by simpa using e.1),
      by simpa using Int.floor_mono e.2⟩
  let site : Sites N := fun k => ⟨⌊v k⌋,mem k⟩
  refine ⟨numbering N site,?_⟩
  unfold Tile.contains
  apply (dist_pi_le_iff (Rat.cast_nonneg.mpr (tile ..).nonneg)).mpr
  intro k
  simp only [Real.dist_eq,EndpointForms.cast,tile,Equiv.symm_apply_apply,site]
  push_cast
  have lo := Int.floor_le (v k)
  have hi := Int.lt_floor_add_one (v k)
  rw [abs_le]
  generalize ⌊v k⌋ = j at lo hi ⊢
  unfold v at lo hi
  constructor <;> field_simp <;> linarith

theorem diameter {N l : ℕ} {i : Fin (count N+1)} {x y : State}
    (hx : (tile N l i).contains x) (hy : (tile N l i).contains y) : dist x y ≤ 2 * ulp l := by
  rw [two_mul]
  apply (dist_triangle_right _ _ (EndpointForms.cast (tile N l i).center)).trans
  exact add_le_add (by simpa [Tile.contains,tile,ulp] using hx)
    (by simpa [Tile.contains,tile,ulp] using hy)

def unit : Features 1 := ⟨fun _ => 1,0,le_rfl⟩

theorem regular (u : Tile) : unit.RegularOn u := by
  constructor <;> intros <;> simp [Features.φ,unit,value]

theorem constant {V : Set State} {N l F : ℕ} (i : Fin (count N+1))
    (f : State → State) {L ε : ℝ} (pos : 0 ≤ L) (fine : L * (2 * ulp l) ≤ ε)
    (gain : ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) ≤ L * dist x y)
    (bound : ∀ x ∈ V, ‖f x‖ ≤ 2^F) (k : Physical) :
    ∃ P : Functional 1, Height P F ∧
      ∀ x ∈ V, (tile N l i).contains x → |P (unit.φ x) - f x k| ≤ ε := by
  by_cases hit : ∃ y ∈ V, (tile N l i).contains y
  · obtain ⟨y,hy,iy⟩ := hit
    let P : Functional 1 := (f y k) • LinearMap.proj 0
    refine ⟨P,?_,?_⟩
    · intro j
      have e := (norm_le_pi_norm (f y) k).trans (bound y hy)
      simpa [P,Subsingleton.elim j 0,Real.norm_eq_abs] using e
    · intro x hx ix
      have e := ((dist_le_pi_dist (f y) (f x) k).trans (gain y hy x hx)).trans
        ((mul_le_mul_of_nonneg_left (diameter iy ix) pos).trans fine)
      simpa [P,Features.φ,unit,value,Real.dist_eq] using e
  · exact ⟨0,by intro j; simp,fun x hx ix => (hit ⟨x,hx,ix⟩).elim⟩

abbrev Params := ℕ × ℚ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def grid (m : ℕ) (R : ℚ) (B d e a p N l : ℕ) : Grid 1 1 (count N) where
  m := m
  R := R
  B := B
  order := d
  radius j := 1 / 2^(e+a*(m-j))
  bits := p
  F := B
  H := 0
  tile := tile N l
  maps := unit
  guards := unit

def candidate (test : Test) (q : Query) (u : Params) : EndpointDomain.Data :=
  let (m,R,B,d,e,a,p,N,l) := u
  (grid m R B d e a p N l).record test q (seed (launch q))

def trial (test : Test) (q : Query) (i : ℕ) :=
  candidate test q ((Encodable.decode (α := Params) i).getD default)

end Mesh
end ThreeBody.EndpointDiscovery
