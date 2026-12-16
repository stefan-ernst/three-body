module

public import ThreeBody.Geometry
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Differential consequences of the 3D Newtonian equations on collision-free intervals. -/
@[expose] public section
noncomputable section
namespace ThreeBody

variable {m : Body → ℝ} {T : Set ℝ} {x w : Path 3} {t : ℝ}

theorem dot_deriv {p q : ℝ → V3} {u v : V3}
    (hp : ∀ k, HasDerivAt (fun s => p s k) (u k) t)
    (hq : ∀ k, HasDerivAt (fun s => q s k) (v k) t) :
    HasDerivAt (fun s => dot (p s) (q s)) (dot u (q t) + dot (p t) v) t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun k s => p s k * q s k) fun k _ =>
    (hp k).fun_mul (hq k)

def radial (p v : Triple) (i j : Body) : ℝ := dot (p j - p i) (v j - v i)

-- Half the second derivative of squared distance, evaluated from one state.
def bend (mass : Body → ℝ) (p v : Triple) (i j : Body) : ℝ :=
  dot (v j - v i) (v j - v i) + dot (p j - p i) (accel mass p j - accel mass p i)

theorem Solves.edge_velocity (h : Solves m T x w) (ht : t ∈ T) (i j : Body) (k : Fin 3) :
    HasDerivAt (fun s => (x s j - x s i) k) ((w t j - w t i) k) t :=
  (h.velocity t ht j k).fun_sub (h.velocity t ht i k)

theorem Solves.radial_deriv (h : Solves m T x w) (ht : t ∈ T) (i j : Body) :
    HasDerivAt (fun s => radial (x s) (w s) i j) (bend m (x t) (w t) i j) t :=
  dot_deriv (p := fun s => x s j - x s i) (q := fun s => w s j - w s i)
    (h.edge_velocity ht i j) (fun k => (h.gravity t ht j k).fun_sub (h.gravity t ht i k))

theorem Solves.distance_deriv (h : Solves m T x w) (ht : t ∈ T) {i j : Body} (hij : i ≠ j) :
    HasDerivAt (fun s => separation (x s i) (x s j))
      (radial (x t) (w t) i j / separation (x t i) (x t j)) t := by
  let p := fun s => x s j - x s i
  have hp := h.edge_velocity ht i j
  have hpos : 0 < Real.sqrt (dot (p t) (p t)) := by
    change 0 < length3 (x t j - x t i)
    rw [edge_length]
    exact h.apart t ht i j hij
  have hd := dot_deriv (p := p) (q := p) hp hp
  simp_rw [← edge_length]
  apply (hd.sqrt (Real.sqrt_pos.mp hpos).ne').congr_deriv
  have swap : dot (w t j - w t i) (p t) = dot (p t) (w t j - w t i) := by
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [swap]
  change (_ + _) / (2 * _) = dot (p t) (w t j - w t i) / Real.sqrt (dot (p t) (p t))
  ring

def halfSquare (x : Path 3) (i j : Body) (s : ℝ) := separation (x s i) (x s j) ^ 2 / 2

theorem Solves.halfSquare_deriv (h : Solves m T x w) (ht : t ∈ T)
    {i j : Body} (hij : i ≠ j) :
    deriv (halfSquare x i j) t = radial (x t) (w t) i j := by
  have hd := h.distance_deriv ht hij
  unfold halfSquare
  simp only [sq]
  rw [((hd.fun_mul hd).div_const 2).deriv,
      div_mul_cancel₀ _ (h.apart t ht i j hij).ne', mul_div_cancel₀ _ (h.apart t ht i j hij).ne']
  ring

theorem Solves.halfSquare_second (h : Solves m T x w) (ho : IsOpen T) (ht : t ∈ T)
    {i j : Body} (hij : i ≠ j) :
    deriv (deriv (halfSquare x i j)) t = bend m (x t) (w t) i j := by
  apply HasDerivAt.deriv
  apply (h.radial_deriv ht i j).congr_of_eventuallyEq
  exact (ho.eventually_mem ht).mono fun _ hs => h.halfSquare_deriv hs hij

-- Kinetic energy minus the three positive binding terms, with G = 1.
def binding (mass : Body → ℝ) (p : Triple) (i j : Body) : ℝ :=
  (mass i * mass j) * (separation (p i) (p j))⁻¹

def energy (mass : Body → ℝ) (p v : Triple) : ℝ :=
  (∑ i, (mass i / 2) * dot (v i) (v i)) -
    (binding mass p 0 1 + binding mass p 0 2 + binding mass p 1 2)

theorem Solves.binding_deriv (h : Solves m T x w) (ht : t ∈ T) {i j : Body} (hij : i ≠ j) :
    HasDerivAt (fun s => binding m (x s) i j)
      (-(m i * m j) * radial (x t) (w t) i j / separation (x t i) (x t j) ^ 3) t := by
  apply (((h.distance_deriv ht hij).fun_inv (h.apart t ht i j hij).ne').const_mul
    (m i * m j)).congr_deriv
  ring

theorem Solves.energy_deriv (h : Solves m T x w) (ht : t ∈ T) :
    HasDerivAt (fun s => energy m (x s) (w s)) 0 t := by
  have kinetic := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => (m i / 2) * dot (w s i) (w s i))
    (A' := fun i => (m i / 2) * (dot (accel m (x t) i) (w t i) + dot (w t i) (accel m (x t) i)))
    (fun i _ => (dot_deriv (p := fun s => w s i) (q := fun s => w s i)
      (h.gravity t ht i) (h.gravity t ht i)).const_mul (m i / 2))
  have pot := ((h.binding_deriv ht (i := 0) (j := 1) (by decide)).fun_add
    (h.binding_deriv ht (i := 0) (j := 2) (by decide))).fun_add
    (h.binding_deriv ht (i := 1) (j := 2) (by decide))
  apply (kinetic.fun_sub pot).congr_deriv
  simp [dot, radial, accel, Fin.sum_univ_three]
  rw [separation_symm (x t 1) (x t 0), separation_symm (x t 2) (x t 0),
      separation_symm (x t 2) (x t 1)]
  ring

theorem Solves.angular_deriv (h : Solves m T x w) (ht : t ∈ T) (k : Fin 3) :
    HasDerivAt (fun s => angular m (x s) (w s) k) 0 t := by
  have moment (i : Body) : HasDerivAt (fun s => cross (x s i) (w s i) k)
      (cross (x t i) (accel m (x t) i) k) t := by
    have prod (a b : Fin 3) := (h.velocity t ht i a).fun_mul (h.gravity t ht i b)
    fin_cases k
    · apply ((prod 1 2).fun_sub (prod 2 1)).congr_deriv
      simp [cross]; ring
    · apply ((prod 2 0).fun_sub (prod 0 2)).congr_deriv
      simp [cross]; ring
    · apply ((prod 0 1).fun_sub (prod 1 0)).congr_deriv
      simp [cross]; ring
  have total := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => m i * cross (x s i) (w s i) k)
    (A' := fun i => m i * cross (x t i) (accel m (x t) i) k)
    (fun i _ => (moment i).const_mul (m i))
  apply total.congr_deriv
  fin_cases k <;> simp [cross, accel, Fin.sum_univ_three] <;>
    rw [separation_symm (x t 1) (x t 0), separation_symm (x t 2) (x t 0),
        separation_symm (x t 2) (x t 1)] <;> ring

theorem Solves.conserved (h : Solves m T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    {s : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    weighted m (w s) = weighted m (w t) ∧
    angular m (x s) (w s) = angular m (x t) (w t) ∧
    energy m (x s) (w s) = energy m (x t) (w t) := by
  have fixed (f : ℝ → ℝ) (hf : ∀ r ∈ T, HasDerivAt f 0 r) : f s = f t :=
    ho.is_const_of_deriv_eq_zero hc (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hf r hr).deriv) hs ht
  exact ⟨funext fun k => fixed (fun r => weighted m (w r) k)
      (fun r hr => momentum_derivative h r hr k),
    funext fun k => fixed (fun r => angular m (x r) (w r) k) (fun _ hr => h.angular_deriv hr k),
    fixed (fun r => energy m (x r) (w r)) (fun _ hr => h.energy_deriv hr)⟩

end ThreeBody
