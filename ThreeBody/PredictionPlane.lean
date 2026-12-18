module

public import ThreeBody.PredictionUniform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! TB-73. The physical mass form ignores reciprocal coordinates.
The two transverse moment rows are its pairings with rotations. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc LaunchVariation

def massForm (m : Body → ℚ) : Z →L[ℝ] Z →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := omega m u
      map_add' := by
        intro x y
        simp [omega,pair,dot,pos,vel,mul_add,Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c x
        simp [omega,pair,dot,pos,vel,mul_sub,Finset.mul_sum,mul_left_comm c] }
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro u
      change omega m (x+y) u = omega m x u + omega m y u
      simp [omega,pair,dot,pos,vel,add_mul,mul_add,Finset.sum_add_distrib]; ring
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro u
      change omega m (c • x) u = c * omega m x u
      simp [omega,pair,dot,pos,vel,mul_sub,Finset.mul_sum, mul_assoc, mul_left_comm c] }

def Vertical (x : Z) := ∀ i, x (.inl i) = 0

theorem mass_skew (m : Body → ℚ) (u v : Z) : massForm m u v = -massForm m v u := by
  change omega m u v = -omega m v u
  rw [omega,omega,pair_comm _ (pos u),pair_comm _ (vel u)]
  ring

theorem mass_vertical (m : Body → ℚ) {v : Z} (hv : Vertical v) (u : Z) :
    massForm m u v = 0 := by
  change omega m u v = 0
  simp [omega,pair,dot,pos,vel,hv _]

theorem mass_radical {m : Body → ℚ} (hm : ∀ i, 0 < m i) {u : Z}
    (eq : ∀ v, massForm m u v = 0) : Vertical u := by
  have eval (i k : Body) :
      omega m u (Pi.single (.inl (.inr (i,k))) 1) = m i * pos u i k ∧
      omega m u (Pi.single (.inl (.inl (i,k))) 1) = -(m i:ℝ) * vel u i k := by
    simp [omega,pair,dot,pos,vel,Pi.single_apply,ite_and]
  rintro (⟨i,k⟩|⟨i,k⟩)
  · have h : (m i:ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
    exact (mul_eq_zero.mp ((eval i k).1.symm.trans (eq _))).resolve_left h
  · have h : (m i:ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
    exact (mul_eq_zero.mp ((eval i k).2.symm.trans (eq _))).resolve_left (neg_ne_zero.mpr h)

def rotation (e : V3) (z : Z) : Z
  | .inl i => physical (fun j => cross e (pos z j)) (fun j => cross e (vel z j)) i
  | .inr _ => 0

def axis₁ : V3 := ![1,0,0]
def axis₂ : V3 := ![0,1,0]

theorem transverse (m : Body → ℚ) (x u : Z) :
    massForm m (rotation axis₁ x) u = fderiv ℝ (moment m) x u 0 ∧
    massForm m (rotation axis₂ x) u = fderiv ℝ (moment m) x u 1 := by
  let z := fun r : ℝ => x+r • u
  have d : HasDerivAt z u 0 := (launch_line u x 0).snd
  have der := (moment_smooth m x).hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp [z])
  have prod (i j k : Body) := (hasDerivAt_pi.mp d (.inl (.inl (i,j)))).fun_mul
    (hasDerivAt_pi.mp d (.inl (.inr (i,k))))
  constructor
  · apply HasDerivAt.unique _ (hasDerivAt_pi.mp der 0)
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((prod i 1 2).fun_sub (prod i 2 1)).const_mul (m i:ℝ))).congr_deriv
    change _ = omega m (rotation axis₁ x) u
    simp [omega,axis₁,pair,dot,pos,vel,rotation,physical,cross,z,Fin.sum_univ_three]
    ring
  · apply HasDerivAt.unique _ (hasDerivAt_pi.mp der 1)
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((prod i 2 0).fun_sub (prod i 0 2)).const_mul (m i:ℝ))).congr_deriv
    change _ = omega m (rotation axis₂ x) u
    simp [omega,axis₂,pair,dot,pos,vel,rotation,physical,cross,z,Fin.sum_univ_three]
    ring

theorem rotation_bracket (m : Body → ℚ) (x : Z) :
    massForm m (rotation axis₁ x) (rotation axis₂ x) = moment m x 2 := by
  change omega m (rotation axis₁ x) (rotation axis₂ x) = _
  simp [omega,axis₁,axis₂,pair,dot,pos,vel,rotation,physical,cross,Fin.sum_univ_three,
    moment,angular,weighted]
  ring

end ThreeBody.PredictionTarget
