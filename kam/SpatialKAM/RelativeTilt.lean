module

public import SpatialKAM.Hamiltonian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! CP Appendix B (B.18)–(B.26) at two planets. The relative rotation
between planes contributes one rank-one term, with no node singularity. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary

def project (u : Node) (x : Vec 2) := u.1 * x 0 + u.2 * x 1

def relativeCoeff (a b : ℝ) (u : Node) := (2 * (a + b) - action u) / (4 * a * b)

def correction (a b : ℝ) (u : Node) (x y : Vec 2) :=
  relativeCoeff a b u * (project u x * project u y)

def distanceSq (a b : ℝ) (u : Node) (x y : Vec 2) :=
  planeSq (x - y) + 2 * correction a b u x y

private theorem projected (u : Node) (c s d t : ℝ) (x y : Vec 2) :
    dot (turn u c s (up x)) (turn u d t (up y)) =
      dot (up x) (up y) - (c + d - c * d * sq u - s * t) * (project u x * project u y) := by
  simp [turn, dot, Fin.sum_univ_three, up, project, sq]
  ring

theorem Valid.relative {a b : ℝ} {u v : Node} (h : Valid a b u v) (x y : Vec 2) :
    dot (tilt a b u (-1) (up x)) (tilt b a u 1 (up y)) =
      dot (up x) (up y) - correction a b u x y := by
  unfold tilt correction
  rw [projected, transverse_comm a b, one_mul, neg_one_mul]
  congr 2
  have ha := h.ha
  have hb := h.hb
  have hg := h.hg
  rw [show sq u = 2 * action u by unfold action; ring]
  rw [div_mul_div_comm (-transverse a b (action u)), neg_mul, ← pow_two]
  unfold coeff relativeCoeff transverse
  rw [add_comm b a, div_pow, Real.sq_sqrt h.rad.le]
  field_simp
  ring

private theorem gram_sum (x y : V3) :
    dot (x + y) (x + y) = dot x x + dot y y + 2 * dot x y := by
  simp [dot, Fin.sum_univ_three]
  ring

private theorem gram_sub (x y : V3) :
    dot (y - x) (y - x) = dot x x + dot y y - 2 * dot x y := by
  simp [dot, Fin.sum_univ_three]
  ring

private theorem plane_sum (x y : Vec 2) :
    planeSq (x + y) = planeSq x + planeSq y + 2 * dot (up x) (up y) := by
  simp [KAM.Kepler.planeSq_fin2, dot, Fin.sum_univ_three, up]
  ring

private theorem plane_sub (x y : Vec 2) :
    planeSq (x - y) = planeSq x + planeSq y - 2 * dot (up x) (up y) := by
  simp [KAM.Kepler.planeSq_fin2, dot, Fin.sum_univ_three, up]
  ring

theorem regular.relative_metrics {x : Flat} (h : regular x) :
    let a := momentum x.1.1
    let b := momentum x.1.2
    let u := x.2.1
    let z := mount x
    dot (z 0 1 - z 0 0) (z 0 1 - z 0 0) = distanceSq a b u x.1.1.1 x.1.2.1 ∧
    dot (z 1 0 + z 1 1) (z 1 0 + z 1 1) / 2 =
      planeSq (x.1.1.2 + x.1.2.2) / 2 - correction a b u x.1.1.2 x.1.2.2 := by
  unfold regular at h
  have same (q p : Vec 2) :=
    h.relative q p
  simp only [tilt, neg_one_mul, neg_div, one_mul,
    transverse_comm (momentum x.1.1) (momentum x.1.2)] at same
  simp only [gram_sub, gram_sum, mount, pack, pairUp, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, common, tilt, one_mul, neg_one_mul, neg_div,
    transverse_comm (momentum x.1.1) (momentum x.1.2), h.passive.inner, h.first.inner,
    h.second.inner, same, up_dot, distanceSq, plane_sub, plane_sum]
  constructor <;> ring

theorem regular.interaction_eq {x : Flat} (h : regular x) :
    let a := momentum x.1.1
    let b := momentum x.1.2
    let u := x.2.1
    interaction (mount x) =
      -1 / Real.sqrt (distanceSq a b u x.1.1.1 x.1.2.1) +
        (planeSq (x.1.1.2 + x.1.2.2) / 2 - correction a b u x.1.1.2 x.1.2.2) := by
  obtain ⟨hd, hk⟩ := h.relative_metrics
  unfold interaction length3
  rw [hd, hk]
  ring

end SpatialKAM.RPS
