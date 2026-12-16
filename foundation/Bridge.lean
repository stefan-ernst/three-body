module

public import LocalNewton
public import ThreeBody.TotalApproach
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Connect the component equations in this repository to flyryan's physical
coordinates. The local convention G = 1 absorbs G into each mass. No rescaling
of positions, velocities or physical time is involved. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation

variable {d : ℕ}

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def weights (M : Masses) : Body → ℝ := ![M.G * M.m₁, M.G * M.m₂, M.G * M.m₃]

def point (v : Vec d) : Point d := WithLp.toLp 2 v

def pack (p : Body → Vec d) : Bodies (Point d) :=
  (point (p 0), point (p 1), point (p 2))

def unpack (Q : Bodies (Point d)) : Body → Vec d :=
  ![Q.1.ofLp, Q.2.1.ofLp, Q.2.2.ofLp]

@[simp] theorem unpack_pack (p : Body → Vec d) : unpack (pack p) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pack_unpack (Q : Bodies (Point d)) : pack (unpack Q) = Q := rfl

theorem norm_gap (u v : Vec d) : ‖point v - point u‖ = separation u v := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, PiLp.sub_apply, point, separation]

theorem ordinary_iff (p : Body → Vec d) :
    Sundman.ordinary (pack p) ↔ ∀ i j, i ≠ j → 0 < separation (p i) (p j) := by
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simp only [leftGap, rightGap, pack, norm_gap]
  constructor
  · rintro ⟨h01, h12, h02⟩ i j h
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | assumption
      | rwa [separation_symm]
  · exact fun h => ⟨h 0 1 (by decide), h 1 2 (by decide), h 0 2 (by decide)⟩

/-- The full acceleration vector, with labels 0,1,2 corresponding to 1,2,3. -/
theorem pack_accel (M : Masses) (p : Body → Vec d) :
    pack (accel (weights M) p) = M.accel (pack p) := by
  refine Prod.ext (PiLp.ext fun k => ?_) (Prod.ext (PiLp.ext fun k => ?_) (PiLp.ext fun k => ?_))
  all_goals
    simp [Masses.accel, pack, pull, norm_gap,
      PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]
    simp [point, accel, Fin.sum_univ_three, weights, separation_symm (p 1) (p 0),
      separation_symm (p 2) (p 0), separation_symm (p 2) (p 1)]
    ring

private theorem point_deriv {f : ℝ → Vec d} {v : Vec d} {t : ℝ} :
    HasDerivAt (fun s => point (f s)) (point v) t ↔
      ∀ k, HasDerivAt (fun s => f s k) (v k) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  constructor
  · intro h
    exact hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)
  · intro h
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt f v t from hasDerivAt_pi.mpr h)

theorem pack_deriv {x : Path d} {v : Body → Vec d} {t : ℝ} :
    HasDerivAt (fun s => pack (x s)) (pack v) t ↔
      ∀ i k, HasDerivAt (fun s => x s i k) (v i k) t := by
  constructor
  · intro h i
    let first := ContinuousLinearMap.fst ℝ (Point d) (Point d × Point d)
    let rest := ContinuousLinearMap.snd ℝ (Point d) (Point d × Point d)
    have h' := rest.hasFDerivAt.comp_hasDerivAt t h
    apply point_deriv.mp
    fin_cases i
    · exact first.hasFDerivAt.comp_hasDerivAt t h
    · exact (ContinuousLinearMap.fst ℝ (Point d) (Point d)).hasFDerivAt.comp_hasDerivAt t h'
    · exact (ContinuousLinearMap.snd ℝ (Point d) (Point d)).hasFDerivAt.comp_hasDerivAt t h'
  · intro h
    have body (i : Body) := (point_deriv (f := fun s => x s i) (v := v i)).mpr (h i)
    exact (body 0).prodMk ((body 1).prodMk (body 2))

/-- The two ordinary Newtonian systems agree on any common set of times.
No continuation convention at binary collisions is assumed. -/
theorem solves_iff (M : Masses) (T : Set ℝ) (x v : Path d) :
    Solves (weights M) T x v ↔ ∀ t ∈ T,
      Sundman.ordinary (pack (x t)) ∧
      HasDerivAt (fun s => pack (x s)) (pack (v t)) t ∧
      HasDerivAt (fun s => pack (v s)) (M.accel (pack (x t))) t := by
  simp only [ordinary_iff, ← pack_accel, pack_deriv]
  constructor
  · exact fun h t ht => ⟨h.apart t ht, h.velocity t ht, h.gravity t ht⟩
  · intro h
    refine ⟨?_, fun t ht => (h t ht).1, fun t ht => (h t ht).2.1, fun t ht => (h t ht).2.2⟩
    intro i
    fin_cases i
    · exact mul_pos M.grav M.h₁
    · exact mul_pos M.grav M.h₂
    · exact mul_pos M.grav M.h₃

end ThreeBody.Foundation
