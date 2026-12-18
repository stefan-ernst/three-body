module

public import SpatialKAM.Tilt
public import SpatialKAM.Recoil
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Poincare.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inclination part of the spatial RPS map. Undo the common
rotation using total spin, then use the first planet's spin. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary

abbrev Flat := (Phase 2 × Phase 2) × Node × Node

def momentum (x : Phase 2) := planeCross x.1 x.2
def regular (x : Flat) := Valid (momentum x.1.1) (momentum x.1.2) x.2.1 x.2.2

def tilt (a b : ℝ) (u : Node) (sign : ℝ) :=
  turn u (coeff a b (action u)) (sign * transverse a b (action u) / a)

def common (g : ℝ) (v : Node) (sign : ℝ) :=
  turn v (1 / (2 * g)) (sign * outer g (action v) / g)

def pairUp (x : Phase 2) (R : V3 → V3) : V3 × V3 := (R (up x.1), R (up x.2))
def pack (x y : V3 × V3) : Canonical := ![![x.1, y.1], ![x.2, y.2]]

def mount (x : Flat) : Canonical :=
  let a := momentum x.1.1
  let b := momentum x.1.2
  let u := x.2.1
  let R := common (a + b - action u) x.2.2 1
  pack (pairUp x.1.1 (R ∘ tilt a b u (-1))) (pairUp x.1.2 (R ∘ tilt b a u 1))

def spinAt (z : Canonical) (i : Fin 2) := cross (z 0 i) (z 1 i)
def total (z : Canonical) := spinAt z 0 + spinAt z 1

def readOuter (j : V3) : Node :=
  let s := outer (length3 j) (length3 j - j 2)
  (-j 0 / s, -j 1 / s)

def readInner (a b g : ℝ) (j : V3) : Node :=
  let s := transverse a b (a + b - g)
  (j 0 / s, j 1 / s)

def down (x : V3) : Vec 2 := ![x 0, x 1]
def pairDown (z : Canonical) (i : Fin 2) (R : V3 → V3) : Phase 2 :=
  (down (R (z 0 i)), down (R (z 1 i)))

def unmount (z : Canonical) : Flat :=
  let a := length3 (spinAt z 0)
  let b := length3 (spinAt z 1)
  let g := length3 (total z)
  let v := readOuter (total z)
  let R := common g v (-1)
  let u := readInner a b g (R (spinAt z 0))
  ((pairDown z 0 (tilt a b u 1 ∘ R), pairDown z 1 (tilt b a u (-1) ∘ R)), u, v)

theorem length_vertical {a : ℝ} (ha : 0 < a) : length3 (vertical a) = a := by
  simp [length3, dot, vertical, Fin.sum_univ_three, ← pow_two, Real.sqrt_sq ha.le]

theorem cross_up (x : Phase 2) : cross (up x.1) (up x.2) = vertical (momentum x) := by
  simp [cross, up, vertical, momentum, planeCross]

theorem down_up (x : Vec 2) : down (up x) = x := by
  funext i
  fin_cases i <;> rfl

theorem common_z {g : ℝ} (hg : 0 < g) (v : Node) :
    common g v 1 (vertical g) 2 = g - action v := by
  simp [common, turn, vertical, action]
  field_simp

theorem transverse_comm (a b r : ℝ) : transverse b a r = transverse a b r := by
  unfold transverse
  rw [add_comm b a, mul_comm (2 * b - r)]

namespace Valid
variable {a b : ℝ} {u v : Node} (h : Valid a b u v)
include h

theorem undo_outer (x : V3) :
    common (a + b - action u) v (-1) (common (a + b - action u) v 1 x) = x := by
  simpa [common, neg_div] using h.passive.undo x

theorem undo_first (x : V3) : tilt a b u 1 (tilt a b u (-1) x) = x := by
  simpa [tilt, neg_div] using h.first.undo x

theorem undo_second (x : V3) : tilt b a u (-1) (tilt b a u 1 x) = x := by
  simpa [tilt, neg_div, transverse_comm a b] using h.second.undo x

theorem read_outer :
    readOuter (common (a + b - action u) v 1 (vertical (a + b - action u))) = v := by
  let g := a + b - action u
  have hl : length3 (common g v 1 (vertical g)) = g := by
    simpa [common, length_vertical h.hg, g] using h.passive.length (vertical g)
  unfold readOuter
  rw [hl, common_z h.hg, sub_sub_cancel]
  have := h.hg
  have := h.ho
  apply Prod.ext <;> simp [common, turn, vertical, g] <;> field_simp

theorem read_inner :
    readInner a b (a + b - action u) (tilt a b u (-1) (vertical a)) = u := by
  have := h.ht
  have := h.ha
  unfold readInner
  rw [sub_sub_cancel]
  apply Prod.ext <;> simp [tilt, turn, vertical] <;> field_simp

end Valid

namespace regular
variable {x : Flat} (h : regular x)
include h

theorem spins :
    let a := momentum x.1.1
    let b := momentum x.1.2
    let u := x.2.1
    let R := common (a + b - action u) x.2.2 1
    spinAt (mount x) 0 = R (tilt a b u (-1) (vertical a)) ∧
    spinAt (mount x) 1 = R (tilt b a u 1 (vertical b)) ∧
    total (mount x) = R (vertical (a + b - action u)) := by
  unfold regular at h
  simp only [total, spinAt, mount, pack, pairUp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, common, tilt, one_mul, neg_one_mul, neg_div,
    transverse_comm (momentum x.1.1) (momentum x.1.2), h.passive.oriented,
    h.first.oriented, h.second.oriented, cross_up, ← turn_add, h.balance, and_self]

theorem lengths :
    length3 (spinAt (mount x) 0) = momentum x.1.1 ∧
    length3 (spinAt (mount x) 1) = momentum x.1.2 ∧
    length3 (total (mount x)) = momentum x.1.1 + momentum x.1.2 - action x.2.1 := by
  obtain ⟨h1, h2, h3⟩ := h.spins
  unfold regular at h
  rw [h1, h2, h3]
  simp only [common, tilt, neg_one_mul, one_mul, neg_div,
    transverse_comm (momentum x.1.1) (momentum x.1.2), h.passive.length,
    h.first.length, h.second.length, length_vertical h.ha, length_vertical h.hb,
    length_vertical h.hg, and_self]

theorem axial :
    scaledAxial (mount x) = momentum x.1.1 + momentum x.1.2 - action x.2.1 - action x.2.2 := by
  change total (mount x) 2 = _
  rw [h.spins.2.2, common_z (Valid.hg h)]

theorem recover : unmount (mount x) = x := by
  obtain ⟨h1, _, h3⟩ := h.spins
  obtain ⟨ha, hb, hg⟩ := h.lengths
  unfold regular at h
  unfold unmount
  simp only [ha, hb, hg]
  simp only [h3, h.read_outer, h1, h.undo_outer, h.read_inner]
  simp only [pairDown, mount, pack, pairUp, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, h.undo_outer, h.undo_first, h.undo_second, down_up]

end regular
end SpatialKAM.RPS
