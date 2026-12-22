module
public import ThreeBody.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-234. A clock that stays nonnegative even on a broken fit.
Only the proof of conditioning needs to divide by the fitted lengths. -/
@[expose] public noncomputable section
namespace ThreeBody.PairClock

def rate (μ r : ℝ) (w : V3) := (dot w w + r^2) / (2*μ)

theorem floor {μ : ℝ} (h : 0 < μ) (r : ℝ) (w : V3) :
    r^2 / (2*μ) ≤ rate μ r w :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left (dot_nonneg w)) (by positivity)

theorem factor {μ r : ℝ} (hm : 0 < μ) (hr : 0 < r) (v : V3) :
    rate μ r (r • v) = r * (1 + (2*(dot v v/2 - μ/r)+1)*r/(2*μ)) := by
  have e : dot (r • v) (r • v) = r^2 * dot v v := by
    simp [dot, Fin.sum_univ_three]
    ring
  rw [rate, e]
  field_simp
  ring

def scaled (r : ℝ) (v : Triple) : Triple := fun i => r • v i

private theorem radial_scaled (r : ℝ) (x v : Triple) (i j : Body) :
    radial x (scaled r v) i j = r * radial x v i j := by
  simp [radial, scaled, dot, Fin.sum_univ_three]
  ring

variable {m : Body → ℝ} {I : Set ℝ} {x v : Path 3} {a b : Body}
  {τ : ℝ → ℝ} {s g : ℝ}

def gap (x : Path 3) (a b : Body) (t : ℝ) := separation (x t a) (x t b)

/-- Pull back a true Newtonian segment. The three equations below
use only polynomial operations apart from the displayed acceleration. -/
theorem pull (H : Solves m I x v) (ht : τ s ∈ I) (ab : a ≠ b) (clock : HasDerivAt τ g s)
    (i j : Body) (ij : i ≠ j) (k : Fin 3) :
    let t := τ s
    let r := gap x a b t
    let w := scaled r (v t)
    ∃ dx dl dw : ℝ,
      HasDerivAt (fun u => x (τ u) i k) dx s ∧
      HasDerivAt (fun u => gap x i j (τ u)) dl s ∧
      HasDerivAt (fun u => scaled (gap x a b (τ u)) (v (τ u)) i k) dw s ∧
      r * dx = g * w i k ∧
      r * gap x i j t * dl = g * radial (x t) w i j ∧
      r^3 * dw = g * (radial (x t) w a b * w i k + r^4 * accel m (x t) i k) := by
  have hp := H.apart _ ht a b ab
  have hq := H.apart _ ht i j ij
  refine ⟨_, _, _, (H.velocity _ ht i k).comp s clock, (H.distance_deriv ht ij).comp s clock,
    ((H.distance_deriv ht ab).mul (H.gravity _ ht i k)).comp s clock, ?_⟩
  dsimp only [gap]
  rw [radial_scaled, radial_scaled]
  simp only [scaled, Pi.smul_apply, smul_eq_mul]
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp

/-- The independent length slots carry constants, not new unstable modes. -/
theorem offset {l r d u : ℝ → ℝ} {p q : ℝ} (hl : HasDerivAt l p s)
    (hd : HasDerivAt d q s) (hr : 0 < r s)
    (length : r s * l s * p = u s) (square : r s * q = 2*u s) :
    HasDerivAt (fun t => l t ^ 2 - d t) 0 s := by
  apply ((hl.fun_pow 2).fun_sub hd).congr_deriv
  norm_num
  apply mul_left_cancel₀ hr.ne'
  linarith only [length,square]

/-- Linearizing a cleared residual at a non-solution includes a term
from the derivative of the denominator times the current defect. -/
theorem linearize {D P : ℝ → ℝ} {d p y z : ℝ} (hD : HasDerivAt D d s)
    (hP : HasDerivAt P p s) (nz : D s ≠ 0) :
    HasDerivAt (fun t => D t * (y+(t-s)*z) - P t)
      (D s * (z - (p*D s-P s*d)/D s^2) + d * (y-P s/D s)) s := by
  apply ((hD.fun_mul ((((hasDerivAt_id' s).sub_const s).mul_const z).const_add y)).fun_sub
    hP).congr_deriv
  field_simp
  ring

/-- Perturbed binary in the Sundman parameter, before the extra clock
factor. `x,v` are one position and physical velocity component;
`b=|V|²`, `u=X·V`, `f=F_k`, `p=X·F`, `q=(r V)·F`.
The four derivatives on the right have no inverse radius. -/
theorem oscillator {r u b x v : ℝ → ℝ} {μ f p q : ℝ} (hr : 0 < r s)
    (dr : HasDerivAt r (u s) s)
    (du : HasDerivAt u (r s * b s - μ + r s*p) s)
    (db : HasDerivAt b (2*q - 2*μ*u s/r s^2) s)
    (dx : HasDerivAt x (r s*v s) s)
    (dv : HasDerivAt v (r s*f - μ*x s/r s^2) s) :
    let h := fun t => b t / 2 - μ/r t
    let A := fun t => (b t - μ/r t)*x t - u t*v t
    HasDerivAt h q s ∧
    HasDerivAt A (2*q*x s - p*(r s*v s) - r s*u s*f) s ∧
    HasDerivAt (fun t => r t*v t) (2*h s*x s - A s + r s^2*f) s ∧
    HasDerivAt u (2*h s*r s + μ + r s*p) s := by
  have pot := (hasDerivAt_const s μ).fun_div dr hr.ne'
  refine ⟨((db.div_const 2).fun_sub pot).congr_deriv ?_,
    (((db.fun_sub pot).fun_mul dx).fun_sub (du.fun_mul dv)).congr_deriv ?_,
    (dr.fun_mul dv).congr_deriv ?_, du.congr_deriv ?_⟩ <;>
    field_simp <;> ring

/-- On a step ending before the true clock runs out, a complete
prefix search cannot jump past the acceptance band. -/
theorem last_cell {t fit : ℝ → ℝ} {S u T ε Δ : ℝ}
    (target : t S = T) (short : t S - t u ≤ Δ)
    (close : |fit u - t u| ≤ ε) :
    T - (Δ + ε) ≤ fit u := by
  linarith [(abs_le.mp close).1]

/-- A prefix hit needs no control beyond the physical target. Even if
the fit continues arbitrarily, an early clock reading is trustworthy. -/
theorem early {t fit : ℝ → ℝ} {S u T ε : ℝ} (hS : 0 ≤ S) (hu : 0 ≤ u)
    (target : t S = T) (mono : MonotoneOn fit (Set.Icc 0 u))
    (close : ∀ z ∈ Set.Icc (0 : ℝ) (min S u), |fit z - t z| ≤ ε)
    (low : fit u < T-ε) :
    u < S ∧ |fit u - t u| ≤ ε := by
  have lt : u < S := by
    by_contra! le
    have a := (abs_le.mp (close S ⟨hS, le_min le_rfl le⟩)).1
    have b := mono (a := S) (b := u) ⟨hS,le⟩ ⟨hu,le_rfl⟩ le
    linarith
  exact ⟨lt, close u ⟨hu,le_min lt.le le_rfl⟩⟩

/-- Decode the *left* trace of a crossing bracket. The true and
fitted clocks are compared only up to the actual stopping time. -/
theorem bracket {t fit : ℝ → ℝ} {S u v T ε Δ : ℝ} (hS : 0 ≤ S)
    (hu : 0 ≤ u) (huv : u ≤ v) (target : t S = T)
    (mono : MonotoneOn fit (Set.Icc 0 v))
    (close : ∀ z ∈ Set.Icc (0 : ℝ) (min S v), |fit z - t z| ≤ ε)
    (step : ∀ z ∈ Set.Icc u (min S v), t z - t u ≤ Δ)
    (low : fit u < T-ε) (high : T-ε ≤ fit v) (he : 0 ≤ ε) :
    u < S ∧ T - t u ≤ Δ+2*ε := by
  have ls := (early hS hu target (mono.mono (Set.Icc_subset_Icc le_rfl huv))
    (fun z hz => close z ⟨hz.1,hz.2.trans (min_le_min_left _ huv)⟩) low).1
  refine ⟨ls, ?_⟩
  rcases le_total S v with h | h
  · have := step S ⟨ls.le, le_min le_rfl h⟩
    linarith
  · have := step v ⟨huv, le_min h le_rfl⟩
    have := (abs_le.mp (close v ⟨hu.trans huv,le_min h le_rfl⟩)).2
    linarith

end ThreeBody.PairClock
