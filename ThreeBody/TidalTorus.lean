module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-179. Finite reductions for a nonperiodic planar carrier.
The analytic iteration and the identification of its section are on paper. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalTorus

/-- The last parameter is scaled spin, not a third polar action. -/
theorem rank {p q r a b ν t : ℝ} (fast : p*r-q^2 ≠ 0)
    (pole : 0 < a*b) (rate : ν^2 = a*b) (time : 0 < t) :
    Matrix.det !![t*p,t*q,0; t*q,t*r,0; 0,0,t*ν] ≠ 0 := by
  have hν : ν ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at rate
    exact pole.ne rate
  rw [Matrix.det_fin_three]
  convert mul_ne_zero (mul_ne_zero (pow_ne_zero 3 time.ne') fast) hν using 1
  simp
  ring

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- One Fourier mode in the complex eigenbasis. The two off-diagonal
divisors see twice the angle, including for the constant mode. -/
def diff (d l m : ℂ) (X : Mat) : Mat :=
  X - d • (!![m,0;0,l] * X * !![l,0;0,m])

private theorem solve {l m d a b c x : ℂ} (unit : l*m = 1)
    (diag : (1-d)*x = a) (up : 1-d*m^2 ≠ 0) (dn : 1-d*l^2 ≠ 0) :
    diff d l m !![x,b/(1-d*m^2); c/(1-d*l^2),-x] = !![a,b;c,-a] := by
  have h₁ := mul_div_cancel₀ b up
  have h₂ := mul_div_cancel₀ c dn
  have h₃ := congrArg (fun z => d*x*z) unit
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diff]
  · linear_combination diag - h₃
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃ - diag

theorem mode {l m d : ℂ} (unit : l*m = 1) (base : 1-d ≠ 0)
    (up : 1-d*m^2 ≠ 0) (dn : 1-d*l^2 ≠ 0) (a b c : ℂ) :
    diff d l m !![a/(1-d),b/(1-d*m^2); c/(1-d*l^2),-(a/(1-d))] =
      !![a,b;c,-a] :=
  solve unit (mul_div_cancel₀ a base) up dn

/-- Adjust the parameter using the diagonal part of its mean derivative.
The mean derivative need not itself commute with the rotation. -/
theorem mean {l m g : ℂ} (unit : l*m = 1) (speed : g ≠ 0)
    (up : 1-m^2 ≠ 0) (dn : 1-l^2 ≠ 0) (a b c u v : ℂ) :
    let δ := a/g
    diff 1 l m !![0,(b-δ*u)/(1-m^2); (c-δ*v)/(1-l^2),0] +
      δ • !![g,u;v,-g] = !![a,b;c,-a] := by
  intro δ
  have h := solve (d := 1) unit (show (1-1:ℂ)*0 = 0 by ring)
    (by simpa using up) (by simpa using dn) (b := b-δ*u) (c := c-δ*v)
  simp only [one_mul, neg_zero] at h
  rw [h]
  have hd : δ*g = a := div_mul_cancel₀ a speed
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hd]

/-- Price of varying the frequency on the good parameter set. -/
theorem inverse_loss {z w : ℂ} {γ : ℝ} (pos : 0 < γ)
    (hz : γ ≤ ‖z‖) (hw : γ ≤ ‖w‖) :
    ‖z⁻¹-w⁻¹‖ ≤ ‖w-z‖ / γ^2 := by
  have nz := norm_pos_iff.mp (pos.trans_le hz)
  have nw := norm_pos_iff.mp (pos.trans_le hw)
  rw [show z⁻¹-w⁻¹ = (w-z)/(z*w) by field_simp, norm_div, norm_mul, sq]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos pos pos)
    (mul_le_mul hz hw pos.le (norm_nonneg _))

variable {E P V : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The section rotation has constant phase speed in the corrected
clock, even though individual flights have different durations. -/
theorem seam {X : Type*} (R : ℝ → X → X)
    (add : ∀ a b x, R a (R b x) = R (a+b) x)
    (s r u u' τ β : ℝ) (ht : 0 < τ) (clock : r = τ+u'-u) (x : X) :
    R (β*((s-r+u')/τ)) (R β x) = R (β*((s+u)/τ)) x := by
  rw [add, clock]
  congr 1
  field_simp
  ring

/-- `W` reads the conserved horizontal momentum variation, `L` inverts
`W F` at nonzero spin. The second readout need only reduce `ker W`. -/
theorem lift (F F' : P →ₗ[ℝ] E) (W W' : E →ₗ[ℝ] P) (L : P →ₗ[ℝ] P)
    (C C' : E →ₗ[ℝ] V) (U : E →ₗ[ℝ] E)
    (right : ∀ p, W (F (L p)) = p)
    (tilt : ∀ p, U (F p) = F' p) (pair : ∀ x, W' (U x) = W x)
    (faithful : ∀ y, W y = 0 → C y = 0 → y = 0)
    (normal : ∀ y, W y = 0 → ‖C' (U y)‖ = ‖C y‖) (x : E) (hx : x ≠ 0) :
    let y := x - F (L (W x))
    let y' := U x - F' (L (W' (U x)))
    W y = 0 ∧ y' = U y ∧ 0 < ‖W x‖^2 + ‖C y‖^2 ∧
      ‖W' (U x)‖^2 + ‖C' y'‖^2 = ‖W x‖^2 + ‖C y‖^2 := by
  intro y y'
  have ker : W y = 0 := by
    unfold y
    rw [map_sub, right, sub_self]
  have equiv : y' = U y := by
    dsimp [y', y]
    rw [pair, map_sub, tilt]
  refine ⟨ker, equiv, ?_, by rw [equiv, normal y ker, pair]⟩
  by_cases h : W x = 0
  · have ne : C y ≠ 0 := by
      intro zero
      have eq := faithful y ker zero
      apply hx
      simpa [y, h] using eq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr ne))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)

end ThreeBody.TidalTorus
