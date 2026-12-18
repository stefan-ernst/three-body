module

public import ThreeBody.EndpointHullPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The affine trial: the polynomial hull enlarges both coordinate
and displacement constraints by at most 259. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull.Affine
open BlockArc

def offset (l : Bool) (x y : Z) := if l then y-x else x

def tube (r : ℕ) (l : Bool) (s : ℝ) : Target := fun x y =>
  ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r ∧ ‖offset l x y‖ ≤ s

variable {r a : ℕ} {l : Bool} {s : ℝ} {x y : Z}

theorem unit (h : tube r l s x y) (i) : |φ (family r 0) x y i| ≤ 1 :=
  unit_cube h.1 h.2.1 i

def test (r : ℕ) (s : ℝ) (l : Bool) (i : Coord) : Functional (width 0) :=
  let u : Functional (width 0) := LinearMap.proj (index 0 (.inl (.inl i)))
  let v : Functional (width 0) := LinearMap.proj (index 0 (.inl (.inr i)))
  ((2:ℝ)^r/s) • (if l then v-u else u)

theorem evaluation (pos : 0 < s) (i : Coord) :
    test r s l i (φ (family r 0) x y) = offset l x y i / s := by
  cases l <;> simp [test,offset,linear]
  field_simp

theorem control (pos : 0 < s) (size : 2*(2:ℝ)^r ≤ 2^a*s)
    (h : outer (family r 0) a (tube r l s) x y) :
    ‖offset l x y‖ ≤ 259*s := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have ht : Height (test r s l i) a := by
    intro j
    have small (k : Fin (width 0)) : |(Pi.single j 1 : Fin (width 0) → ℝ) k| ≤ 1 := by
      rw [Pi.single_apply]
      split <;> norm_num
    simp only [test,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos
      (by positivity : 0 < (2:ℝ)^r/s)]
    apply le_trans (b := 2^r/s*2)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      · apply (abs_sub ..).trans
        exact (add_le_add (small _) (small _)).trans (by norm_num)
      · exact (small _).trans (by norm_num)
    · rw [div_mul_eq_mul_div,div_le_iff₀ pos,mul_comm]
      exact size
  have b := h (test r s l i) ⟨ht,fun u v mem => by
    rw [evaluation pos,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
    exact (norm_le_pi_norm _ i).trans mem.2.2⟩
  rw [evaluation pos,abs_div,abs_of_pos pos] at b
  norm_num [width] at b
  exact (div_le_iff₀ pos).mp b

end ThreeBody.EndpointDiscovery.Hull.Affine
