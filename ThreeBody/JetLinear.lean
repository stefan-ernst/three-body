module

public import ThreeBody.BlockReference
public import ThreeBody.CellVariation
import Mathlib.Tactic.Ring

/-! TB-75. Differentiate a formal cell in a real launch parameter.
Each product coefficient is a finite sum, so no time-series convergence
is needed for the variational equation. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.JetLinear
open BlockArc BlockCheck Chart PowerSeries

/-- A derivative in the launch parameter, at zero, for every time coefficient. -/
structure HasSlope (f : ℝ → PowerSeries ℝ) (df : PowerSeries ℝ) : Prop where
  coeff : ∀ n, HasDerivAt (fun s => PowerSeries.coeff n (f s)) (PowerSeries.coeff n df) 0

namespace HasSlope
variable {f g : ℝ → PowerSeries ℝ} {df dg : PowerSeries ℝ}

theorem unique (hf : HasSlope f df) (hg : HasSlope f dg) : df = dg :=
  PowerSeries.ext fun n => (hf.coeff n).unique (hg.coeff n)

theorem const (a : PowerSeries ℝ) : HasSlope (fun _ => a) 0 := by
  constructor
  intro n
  rw [map_zero]
  exact hasDerivAt_const _ _

theorem add (hf : HasSlope f df) (hg : HasSlope g dg) :
    HasSlope (fun s => f s + g s) (df + dg) := by
  constructor
  intro n
  simp only [map_add]
  exact (hf.coeff n).fun_add (hg.coeff n)

theorem sub (hf : HasSlope f df) (hg : HasSlope g dg) :
    HasSlope (fun s => f s - g s) (df - dg) := by
  constructor
  intro n
  simp only [map_sub]
  exact (hf.coeff n).fun_sub (hg.coeff n)

theorem neg (hf : HasSlope f df) : HasSlope (fun s => -f s) (-df) := by
  simpa using (const 0).sub hf

theorem sum {ι : Type} [Fintype ι] {a : ι → ℝ → PowerSeries ℝ} {b : ι → PowerSeries ℝ}
    (h : ∀ i, HasSlope (a i) (b i)) : HasSlope (fun s => ∑ i, a i s) (∑ i, b i) := by
  constructor
  intro n
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun i _ => (h i).coeff n

theorem mul (hf : HasSlope f df) (hg : HasSlope g dg) :
    HasSlope (fun s => f s * g s) (df * g 0 + f 0 * dg) := by
  constructor
  intro n
  simp only [map_add, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ => (hf.coeff p.1).fun_mul (hg.coeff p.2)

theorem const_mul (c : PowerSeries ℝ) (hf : HasSlope f df) :
    HasSlope (fun s => c * f s) (c * df) := by
  simpa using (const c).mul hf

theorem cube (hf : HasSlope f df) :
    HasSlope (fun s => f s ^ 3) (3 * (f 0 * f 0 * df)) := by
  rw [show 3 * (f 0 * f 0 * df) = (df * f 0 + f 0 * df) * f 0 + f 0 * f 0 * df by ring]
  simpa only [pow_succ, pow_zero, one_mul] using (hf.mul hf).mul hf

/-- Formal time differentiation commutes with coefficientwise launch differentiation. -/
theorem time (hf : HasSlope f df) :
    HasSlope (fun s => derivative (f s)) (derivative df) := by
  constructor
  intro n
  simp only [coeff_derivative]
  exact (hf.coeff (n+1)).mul_const _

theorem field (m : Body → PowerSeries ℝ) {z : ℝ → Coord → PowerSeries ℝ}
    {u : Coord → PowerSeries ℝ} (hz : ∀ i, HasSlope (fun s => z s i) (u i)) (l : Coord) :
    HasSlope (fun s => BlockArc.field m (z s) l) (Flat.directional m (z 0) u l) := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact hz _
  · simp only [BlockArc.field, Flat.directional, mul_assoc (m _)]
    refine sum fun j => ?_
    by_cases h : i = j
    · simp only [ite_eq_left h]
      exact const 0
    simp only [ite_eq_right h]
    exact const_mul _ (((hz _).sub (hz _)).mul (hz _).cube)
  · simp only [BlockArc.field, Flat.directional, neg_mul]
    exact ((hz _).cube.mul (sum fun _ => ((hz _).sub (hz _)).mul ((hz _).sub (hz _)))).neg

end HasSlope

section Basis
variable {R : Type} [CommRing R] (m : Body → R) (z : Coord → R)

private theorem directional_smul (a : R) (v : Coord → R) (l : Coord) :
    Flat.directional m z (a • v) l = Flat.directional m z v l * a := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · simp [Flat.directional,vel,mul_comm]
  · rw [Flat.directional, Flat.directional, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [zero_mul]
    simp only [pos, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Flat.directional, pos, vel, Pi.smul_apply, smul_eq_mul, neg_mul, add_mul]
    congr 2
    · ring
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem directional_sum (v : Coord → Coord → R) (l : Coord) :
    Flat.directional m z (∑ k, v k) l = ∑ k, Flat.directional m z (v k) l := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · simp only [Flat.directional, vel, Finset.sum_apply]
  · simp only [Flat.directional]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp
    simp only [pos, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  · simp only [Flat.directional, pos, vel, Finset.sum_apply, ← Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_add_distrib]
    congr 2
    · rw [Finset.mul_sum _ _ (z _ * z _), Finset.mul_sum _ _ 3, Finset.sum_mul]
    conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The exact coordinate expansion used by the learner's Jacobian. -/
theorem directional_basis (u : Coord → R) (l : Coord) :
    Flat.directional m z u l = ∑ k, Flat.directional m z (Pi.single k 1) l * u k := by
  have hu : (∑ k, u k • (Pi.single k 1 : Coord → R)) = u := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [hu, directional_smul] using directional_sum m z
    (fun k => u k • (Pi.single k 1 : Coord → R)) l

end Basis

/-- Launch derivatives of all Taylor coefficients in a single cell. -/
def tangent (m : Body → ℚ) (h : ℚ) (x : ℝ → Z) (l : Coord) : PowerSeries ℝ :=
  PowerSeries.mk fun j => deriv (fun s => MvPolynomial.eval (x s) (Cell.poly m h j l)) 0

theorem coeff_tangent (m : Body → ℚ) (h : ℚ) (x : ℝ → Z) (j : ℕ) (l : Coord) :
    coeff j (tangent m h x l) =
      deriv (fun s => MvPolynomial.eval (x s) (Cell.poly m h j l)) 0 :=
  coeff_mk _ _

theorem formal_slope (m : Body → ℚ) (h : ℚ) {x : ℝ → Z}
    (hx : ∀ l, DifferentiableAt ℝ (fun s => x s l) 0) (l : Coord) :
    HasSlope (fun s => Cell.formal m h (x s) l) (tangent m h x l) := by
  constructor
  intro j
  simp only [Cell.coeff_poly, coeff_tangent]
  let v := fun i => (MvPolynomial.C (deriv (fun s => x s i) 0) : MvPolynomial Coord ℝ)
  have dx : HasDerivAt x (fun i => MvPolynomial.eval (x 0) (v i)) 0 := by
    simp only [v, MvPolynomial.eval_C]
    exact hasDerivAt_pi.mpr fun i => (hx i).hasDerivAt
  exact (CellLie.chain (v := v) dx (Cell.poly m h j l)).differentiableAt.hasDerivAt

theorem formal_ode (m : Body → ℚ) (h : ℚ) {x : ℝ → Z}
    (hx : ∀ l, DifferentiableAt ℝ (fun s => x s l) 0) (l : Coord) :
    derivative (tangent m h x l) = ∑ k, (C (h:ℝ) *
      Flat.directional (fun j => C (m j:ℝ)) (Cell.formal m h (x 0)) (Pi.single k 1) l) *
        tangent m h x k := by
  have d := (formal_slope m h hx l).time
  simp only [Cell.formal_ode] at d
  have rhs := HasSlope.const_mul (C (h:ℝ)) (HasSlope.field (fun j => C (m j:ℝ))
    (z := fun s => Cell.formal m h (x s)) (formal_slope m h hx) l)
  rw [d.unique rhs, directional_basis, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem flow_differentiable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
    {R r ρ : ℝ} {m : ℕ} {G : Set Z} {φ : ℕ → CZ → CZ}
    (a : Tubes m c.depth c.box c.n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m c.depth c.n) (hd : c.depth ≤ m)
    (hn : 20*m+10 ≤ c.n) (hR : 2^c.box+1 ≤ R) (motion : Cell.Motion c q mesh flow R)
    {i : ℕ} (hi : i ≤ 2^c.n) (b l : Coord) :
    DifferentiableAt ℝ (fun s => flow i (mesh 0 + Pi.single b s) l) 0 := by
  have along : flow i (mesh 0) = mesh i := by simpa using motion.along 0 i (by simpa using hi)
  have disk := Cell.line_disk a hr hρ hd hn hR hi along b (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at disk
  exact (disk.slope (ulp_pos _) ⟨le_rfl, (ulp_pos _).le⟩).1.differentiableAt

end ThreeBody.BlockLearn.JetLinear
