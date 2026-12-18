import ThreeBody.TidalClock

namespace Review
open Set

-- Neither the corrected momentum nor a bound on its drift is supplied.
theorem tide {T M : ℝ} {θ d h p g b A E : ℝ → ℝ}
    (time : 0 ≤ T) (angle : θ 0 = 0) (radial : d 0 = 0) (spin : h 0 = 1)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ d t ∧
      DifferentiableAt ℝ h t ∧ DifferentiableAt ℝ p t ∧ DifferentiableAt ℝ (deriv p) t ∧
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ b t ∧
      DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ E t)
    (initial : A 0 = 0 ∧ E 0 = 0) (cap : ∀ t ∈ Icc 0 T, E t ≤ M)
    (torque : ∀ t ∈ Icc 0 T,
      |deriv h t - 3*p t*b t| + 3/4*(|p t*(deriv g t - 4*b t)| +
        |deriv p t*(deriv b t + g t)| + |deriv (deriv p) t*b t|) ≤ deriv E t)
    (clock : ∀ t ∈ Icc 0 T,
      |deriv θ t - 1 + 3*(h t - 1) - 2*deriv d t| +
        9/4*(|p t*g t| + |deriv p t*b t|) ≤ deriv A t) :
    |θ T - (1 + 9/4*p 0*g 0)*T| ≤
      2*|d T| + A T + (3*M + 9/4*|deriv p 0*b 0|)*T :=
  ThreeBody.TidalClock.phase time angle radial spin smooth initial cap torque clock

end Review
