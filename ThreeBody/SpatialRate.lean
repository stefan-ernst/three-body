module

public import ThreeBody.SpatialObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of time units changes the deformation, even though it
preserves the physical query. Very slow clocks always hit an obstruction. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Filter Topology Set

def Input.reclock (a : Input) (s : ℝ) : Input :=
  ⟨fun i => a.m i/s^2, a.p, fun i k => a.v i k/s⟩

@[simp] theorem Input.reclock_one (a : Input) : a.reclock 1 = a := by
  simp [reclock]

structure AtRate (a : Input) (s R : ℝ) : Prop where
  pos : 0 < s
  test : Admits (a.reclock s) R

variable {a : Input} {s R t : ℝ}

namespace AtRate
variable (h : AtRate a s R)
include h

theorem solution :
    Solves a.m ray (fun t => (a.reclock s).position (s*t))
      (fun t => s • (a.reclock s).velocity (s*t)) := by
  have hs := h.pos
  have b := h.test.solves
  have d (u : ℝ) : HasDerivAt (fun z => s*z) s u :=
    ((hasDerivAt_id' u).const_mul s).congr_deriv (mul_one _)
  constructor
  · intro i
    exact (div_pos_iff_of_pos_right (by positivity : 0 < s^2)).mp (b.positive i)
  · intro u hu
    exact b.apart _ (mul_nonneg hs.le hu)
  · intro u hu i k
    exact ((b.velocity _ (mul_nonneg hs.le hu) i k).comp u (d u)).congr_deriv (mul_comm _ _)
  · intro u hu i k
    apply (((b.gravity _ (mul_nonneg hs.le hu) i k).comp u (d u)).const_mul s).congr_deriv
    simp only [accel,Input.reclock,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · simp
    · field_simp

theorem identify {x v : Path 3} (ht : 0 ≤ t) (b : Solves a.m (Icc 0 t) x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) (i j : Body) :
    separation (x t i) (x t j) = separation ((a.reclock s).position (s*t) i)
      ((a.reclock s).position (s*t) j) := by
  apply Escape.pair_unique b h.solution ht _ _ i j
  · simpa [Input.reclock] using hx
  · rw [hv,mul_zero,Input.velocity_zero]
    funext l k
    simp [Input.reclock,mul_div_cancel₀ _ h.pos.ne']

theorem query {x v : Path 3} (ht : 0 ≤ t) (b : Solves a.m (Icc 0 t) x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) (p k : ℕ) (budget : R*(s*t) ≤ 2^k)
    (i j : Body) :
    2*|separation (x t i) (x t j)-(a.reclock s).predict (p+k) (s*t) i j| ≤ 1/2^p := by
  rw [h.identify ht b hx hv]
  have sol := h.test.solves
  exact h.test.finite_query (mul_nonneg h.pos.le ht)
    ⟨sol.positive,fun u hu => sol.apart u hu.1,fun u hu => sol.velocity u hu.1,
      fun u hu => sol.gravity u hu.1⟩ (Input.position_zero _) (Input.velocity_zero _)
    p k budget i j

theorem separation (ht : 0 ≤ t) (i j : Body) (ij : i ≠ j) :
    R/2*(1+5*(s*t)) ≤ ThreeBody.separation ((a.reclock s).position (s*t) i)
      ((a.reclock s).position (s*t) j) :=
  h.test.separation_bound (mul_nonneg h.pos.le ht) i j ij

end AtRate

theorem Input.reclock_energy (a : Input) (hs : 0 < s) :
    (a.reclock s).E = a.E/s^4 := by
  simp only [Input.E,energy,dot,binding,reclock,Fin.sum_univ_three]
  field_simp

theorem Input.negative (h : a.E < 0) (hs : 0 < s) (Y : ℝ → ℂ → State) :
    ¬ Disk (a.reclock s) Y := by
  intro d
  have bad := d.energy_target
  rw [Input.reclock_energy _ hs] at bad
  exact (div_neg_of_neg_of_pos h (by positivity)).not_ge bad

-- Evaluate at the interior parameter r=s. Multiplying by s² removes
-- all the poles; at s=0 only the negative potential remains.
private def score (a : Input) (s : ℝ) :=
  let u : Triple := fun i k => 5*(1-s)*a.p i k + a.v i k
  s * (∑ i, a.m i / 2 * dot (u i) (u i)) -
    (binding a.m a.p 0 1 + binding a.m a.p 0 2 + binding a.m a.p 1 2)

private theorem score_eq (a : Input) (hs : 0 < s) :
    score a s = s^2 * ((a.reclock s).deform s).E := by
  simp only [score,Input.E,energy,binding,dot,Input.reclock,Input.deform,Fin.sum_univ_three]
  field_simp
  ring

theorem slow_clocks (hm : ∀ i, 0 < a.m i)
    (hp : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y, ¬ Disk (a.reclock s) Y := by
  have b (i j : Body) (ij : i ≠ j) : 0 < binding a.m a.p i j :=
    mul_pos (mul_pos (hm i) (hm j)) (inv_pos.mpr (hp i j ij))
  have h : score a 0 < 0 := by
    simp only [score,zero_mul,zero_sub]
    exact neg_neg_of_pos (add_pos (add_pos (b 0 1 (by decide)) (b 0 2 (by decide)))
      (b 1 2 (by decide)))
  have c : Continuous (score a) := by unfold score dot; fun_prop
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1),
    (c.continuousWithinAt (s:=Ioi 0)).tendsto.eventually_lt_const h] with s hs he
  intro Y d
  rw [score_eq _ hs.1] at he
  exact he.not_ge (mul_nonneg (sq_nonneg _) (d.energy_path hs))

end ThreeBody.Spatial
