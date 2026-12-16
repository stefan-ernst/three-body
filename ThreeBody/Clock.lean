module

public import ThreeBody.Generators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Test a common dilation and a change of clock on the relative equations.
For each spatial coordinate let q = (x₁−x₀, x₂−x₀). Set
  z = q/ρ,  p = ρ q' − ρ' q,  dτ/dt = 1/ρ².
Then dz/dτ = p and dp/dτ = (ρ⁴ K − ρ³ ρ'' I) z.
The derivative statements below are in physical time, with dτ/dt explicit. -/
@[expose] public section
noncomputable section
namespace ThreeBody
open Filter Topology

abbrev Pair := Fin 2 → ℝ
def edges (x : Path 3) (k : Fin 3) (t : ℝ) : Pair :=
  ![x t 1 k - x t 0 k, x t 2 k - x t 0 k]

def lengths (x : Path 3) (t : ℝ) : Sides :=
  ⟨separation (x t 0) (x t 1), separation (x t 0) (x t 2), separation (x t 1) (x t 2)⟩

def scaledForce (K : Square 2) (ρ ρ'' : ℝ) : Square 2 :=
  ρ^4 • K + (-(ρ^3 * ρ'')) • 1

variable {m : Body → ℝ} {T : Set ℝ} {x w : Path 3} {t : ℝ}

theorem Solves.edge_system (h : Solves m T x w) (ht : t ∈ T) (k : Fin 3) (i : Fin 2) :
    HasDerivAt (fun s => edges x k s i) (edges w k t i) t ∧
    HasDerivAt (fun s => edges w k s i)
      ((force m (lengths x t)).mulVec (edges x k t) i) t := by
  constructor
  · fin_cases i
    · exact h.edge_velocity ht 0 1 k
    · exact h.edge_velocity ht 0 2 k
  · have hd := h.relative_deriv ht (i.natAdd 2) k
    fin_cases i <;> simpa [force, lengths, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      edges, coeff, relative, read_distances, Fin.sum_univ_four, invCube] using hd

def scaledPosition (ρ : ℝ → ℝ) (q : ℝ → Pair) (s : ℝ) : Pair := (ρ s)⁻¹ • q s
def scaledVelocity (ρ σ : ℝ → ℝ) (q v : ℝ → Pair) (s : ℝ) : Pair :=
  ρ s • v s - σ s • q s

theorem Solves.clock_system (h : Solves m T x w) (ht : t ∈ T)
    {ρ σ : ℝ → ℝ} {γ : ℝ} (hr : ρ t ≠ 0)
    (hρ : HasDerivAt ρ (σ t) t) (hσ : HasDerivAt σ γ t) (k : Fin 3) (i : Fin 2) :
    HasDerivAt (fun s => scaledPosition ρ (edges x k) s i)
      (scaledVelocity ρ σ (edges x k) (edges w k) t i / ρ t ^ 2) t ∧
    HasDerivAt (fun s => scaledVelocity ρ σ (edges x k) (edges w k) s i)
      ((scaledForce (force m (lengths x t)) (ρ t) γ).mulVec
        (scaledPosition ρ (edges x k) t) i / ρ t ^ 2) t := by
  obtain ⟨hq, hv⟩ := h.edge_system ht k i
  constructor
  · apply ((hρ.fun_inv hr).fun_mul hq).congr_deriv
    simp only [scaledVelocity, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · apply ((hρ.fun_mul hv).fun_sub (hσ.fun_mul hq)).congr_deriv
    simp only [scaledForce, scaledPosition, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem scaled_commute_iff (hm : ∀ i, 0 < m i) (S : (Square 2)ˣ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℝ) (r s : Sides) :
    Commute (rebase S (scaledForce (force m r) a c))
      (rebase S (scaledForce (force m s) b d)) ↔ wedge r s = 0 := by
  rw [commute_rebase, scaledForce, scaledForce,
    commute_affine _ _ (pow_ne_zero _ ha) (pow_ne_zero _ hb), force_commute_iff hm]

-- If a family contains a non-equilateral isosceles triangle, commutation
-- forces every other member to preserve that same pair of equal sides.
theorem wedge_isosceles {r s : Sides} (he : r.r01 = r.r02) (hne : r.r01 ≠ r.r12) :
    wedge r s = 0 ↔ s.r01 = s.r02 := by
  have hf : wedge r s = (invCube r.r01 - invCube r.r12) *
      (invCube s.r02 - invCube s.r01) := by
    simp [wedge, contrast, ← he]
    ring
  rw [hf, mul_eq_zero, or_iff_right (sub_ne_zero.mpr (invCube_injective.ne hne)),
    sub_eq_zero, invCube_injective.eq_iff, eq_comm]

-- A trajectory-level obstruction: unequal radial products at such an instant
-- force noncommutation, for every nonvanishing dilation and every fixed basis.
theorem Solves.no_commuting_clock (h : Solves m T x w) (ho : IsOpen T) (ht : t ∈ T)
    (he : (lengths x t).r01 = (lengths x t).r02)
    (hne : (lengths x t).r01 ≠ (lengths x t).r12)
    (hr : radial (x t) (w t) 0 1 ≠ radial (x t) (w t) 0 2)
    (S : (Square 2)ˣ) (ρ γ : ℝ → ℝ) (hp : ∀ s ∈ T, ρ s ≠ 0) :
    let B := fun s => rebase S (scaledForce (force m (lengths x s)) (ρ s) (γ s))
    ¬ ∀ s ∈ T, Commute (B t) (B s) := by
  intro B hall
  have equal : halfSquare x 0 1 =ᶠ[𝓝 t] halfSquare x 0 2 := by
    apply (ho.eventually_mem ht).mono
    intro s hs
    have hw := (scaled_commute_iff h.positive S (hp t ht) (hp s hs)
      (γ t) (γ s) (lengths x t) (lengths x s)).mp (hall s hs)
    exact congrArg (fun d => d^2 / 2) ((wedge_isosceles he hne).mp hw)
  apply hr
  rw [← h.halfSquare_deriv ht (show (0 : Body) ≠ 1 by decide),
      ← h.halfSquare_deriv ht (show (0 : Body) ≠ 2 by decide)]
  exact equal.deriv_eq

end ThreeBody
