module

public import ThreeBody.PredictionCenter
public import ThreeBody.PredictionModes
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-! TB-73. Exactness on the real phase cover rules out a nonzero
constant pullback. Integer differences of the primitive commute. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Set

theorem PeriodOne.deriv {G : Five → Z} (p : PeriodOne G) :
    PeriodOne (fderiv ℝ G) := by
  intro t j
  rw [← fderiv_comp_add_right,show (fun x => G (x + fun i => (j i:ℝ))) = G from
    funext fun x => p x j]

private theorem periods_symmetric {A : Five →L[ℝ] Five →L[ℝ] ℝ}
    {α : Five → Five →L[ℝ] ℝ} (p : PeriodOne α)
    {F : Five → ℝ} (d : ∀ t, HasFDerivAt F (α t - A t) t) (u v : Five) :
    A u v = A v u := by
  have step (j : Fin 5 → ℤ) (x : Five) :
      let z := fun i => (j i:ℝ)
      F (x+z) - F x + A z x = F z - F 0 := by
    let z := fun i => (j i:ℝ)
    let f := fun y => F (y+z) - F y + A z y
    have df (y) : HasFDerivAt f (0 : Five →L[ℝ] ℝ) y := by
      have h := (((hasFDerivAt_comp_add_right z).mpr (d (y+z))).sub (d y)).add
        (A z).hasFDerivAt
      rw [show α (y+z) = α y from p y j,map_add] at h
      convert! h using 1
      abel
    have e := is_const_of_fderiv_eq_zero (fun y => (df y).differentiableAt)
      (fun y => (df y).fderiv) x 0
    simpa [f,z] using e
  have basis (i j : Fin 5) :
      A (Pi.single i 1) (Pi.single j 1) = A (Pi.single j 1) (Pi.single i 1) := by
    have s (k : Fin 5) : (fun l => ((Pi.single k (1:ℤ) : Fin 5 → ℤ) l:ℝ)) = Pi.single k 1 := by
      funext l; simp [Pi.single_apply]
    have a := step (Pi.single i 1) (Pi.single j 1)
    have b := step (Pi.single j 1) (Pi.single i 1)
    simp only [s] at a b
    rw [add_comm (Pi.single j 1 : Five)] at a
    linarith
  have split (x : Five) : x = ∑ i, x i • (Pi.single i 1 : Five) := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [split u,split v]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [basis]; ring

theorem isotropic_of_constant {G : Five → Z} {m : Body → ℚ}
    (a : PeriodicImage G)
    (same : ∀ t u v, massForm m (fderiv ℝ G t u) (fderiv ℝ G t v) =
      massForm m (fderiv ℝ G 0 u) (fderiv ℝ G 0 v)) : Isotropic m G := by
  let T := fderiv ℝ G 0
  let A : Five →L[ℝ] Five →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ Five Z ℝ).flip T).comp ((massForm m).comp T)
  let α := fun t => (massForm m (G t)).comp (fderiv ℝ G t)
  let β := fun t => α t - A t
  have p : PeriodOne G := a.period
  have periodic : PeriodOne α := by intro t j; unfold α; rw [p t j,p.deriv t j]
  have der (t) := (((massForm m).hasFDerivAt.comp t
    (a.analytic t).differentiableAt.hasFDerivAt).clm_comp
      (a.analytic t).fderiv.differentiableAt.hasFDerivAt).sub A.hasFDerivAt
  have smooth : Differentiable ℝ β := fun t => (der t).differentiableAt
  have eval (t u v) : fderiv ℝ β t u v =
      massForm m (G t) (fderiv ℝ (fderiv ℝ G) t u v) := by
    have h : HasFDerivAt β _ t := der t
    rw [h.fderiv]
    change massForm m (G t) (fderiv ℝ (fderiv ℝ G) t u v) +
      massForm m (fderiv ℝ G t u) (fderiv ℝ G t v) -
      massForm m (fderiv ℝ G 0 u) (fderiv ℝ G 0 v) = _
    rw [same,add_sub_cancel_right]
  have sym (t : Five) (_ : t ∈ univ) (u v : Five) : fderiv ℝ β t u v = fderiv ℝ β t v u := by
    rw [eval,eval,((a.analytic t).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) u v]
  obtain ⟨F,d⟩ := (convex_univ (𝕜 := ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ smooth.differentiableOn sym
  intro t u v
  rw [same]
  have e : massForm m (T u) (T v) = massForm m (T v) (T u) :=
    periods_symmetric (A := A) periodic (F := F) (fun t => d t trivial) u v
  change massForm m (T u) (T v) = 0
  linarith [mass_skew m (T u) (T v)]

end ThreeBody.PredictionTarget
