import ThreeBody.TidalClock
import ThreeBody.ReturningClock
import ThreeBody.SecularClock
import ThreeBody.LockedClock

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

-- The true rotating modes need not track fixed Kepler phases.
theorem modes {n : ℕ} {T K M b : ℝ} {f v : ℝ → ℂ} {z : Fin n → ℝ → ℂ}
    {a : Fin n → ℂ} {w q : Fin n → ℝ → ℝ}
    (time : 0 ≤ T) (initial : f 0 = 0) (rate : 0 ≤ K)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t)
    (dz : ∀ i t, t ∈ Icc 0 T → HasDerivAt (z i) (Complex.I * w i t * z i t) t)
    (unit : ∀ i t, t ∈ Icc 0 T → ‖z i t‖ = 1)
    (size : ∑ i, ‖a i‖ ≤ M)
    (res : ∀ t ∈ Icc 0 T, ‖v t - ∑ i, a i * q i t * z i t‖ +
      ∑ i, ‖a i‖ * |q i t - w i t| ≤ K * ‖f t‖ + b) :
    ‖f T‖ ≤ M + gronwallBound M K (K*M+b) T :=
  ThreeBody.ReturningClock.modes time initial rate df dz unit size res

theorem spin {h H l L ε ν U U₀ C C₀ B : ℝ}
    (inner : 9/10 ≤ h) (outer : 9/10 ≤ H) (pos : 0 ≤ ε)
    (momentum : 4*ε*(H-1) = -ν*(h-1))
    (energy : (l^2-1)/(2*h^2) + 4*ε*((L^2-1)/(2*H^2)) + U = -1/2 - 2*ε + U₀)
    (potential : |U - U₀ + 3/4*ε^3*(C-C₀)| ≤ B) :
    |(1-ν)*(h-1) - 3/4*ε^3*(C-C₀)| ≤
      l^2 + 2*(h-1)^2 + 4*ε*(L^2 + 2*(H-1)^2) + B :=
  ThreeBody.ReturningClock.spin inner outer pos momentum energy potential

theorem returns {θ d h C S : ℝ → ℝ} {a β γ T U V W : ℝ}
    (time : 0 ≤ T) (origin : d 0 = 0)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ d t ∧
      DifferentiableAt ℝ S t)
    (energy : ∀ t ∈ Icc 0 T, |h t - 1 - a*(C t - C 0)| ≤ U)
    (radial : ∀ t ∈ Icc 0 T,
      |deriv θ t - 1 + 3*(h t - 1) - 2*deriv d t + β + γ*C t| ≤ V)
    (beat : ∀ t ∈ Icc 0 T, |deriv S t - C t| ≤ W) :
    |θ T - θ 0 - (1 - β + 3*a*C 0)*T| ≤ 2*|d T| +
      |3*a+γ| * |S T - S 0| + (3*U + V + |3*a+γ| * W)*T :=
  ThreeBody.ReturningClock.phase time origin smooth energy radial beat

-- The mean action may drift. Neither its values after launch nor
-- the phase error are bounded in the premises.
theorem action {T ω c A D : ℝ} {φ z u : ℝ → ℝ}
    (time : 0 ≤ T) (start : |z 0 - c| ≤ A) (drift : 0 ≤ D)
    (small : |c| + (A+D*T) ≤ 1/2)
    (dz : ∀ t ∈ Icc 0 T, HasDerivAt z (u t) t)
    (bound : ∀ t ∈ Icc 0 T, |u t| ≤ D)
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt φ (ω / (1+z t)^3) t) :
    |φ T - φ 0 - ω*(1-3*c)*T| ≤
      |ω| * (3*(A+D*T) + 96*(|c| + (A+D*T))^2)*T :=
  ThreeBody.SecularClock.action time start drift small dz bound rate

theorem recoil {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x u : ℝ → E} {y v : ℝ → F} {T d K b M : ℝ}
    (time : 0 ≤ T) (scale : 0 < d) (small : d ≤ 1) (lip : 0 ≤ K)
    (initial : ‖x 0‖ ≤ M ∧ ‖y 0‖ ≤ d*M)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (v t) t)
    (defect : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ K*(‖x t‖+‖y t‖)+b ∧
      ‖v t‖ ≤ d*(K*(‖x t‖+‖y t‖)+b)) :
    ‖x T‖ ≤ gronwallBound M (2*K) b T ∧ ‖y T‖ ≤ d*gronwallBound M (2*K) b T :=
  ThreeBody.SecularClock.recoil time scale small lip initial dx dy defect

open scoped RealInnerProductSpace

theorem nonradial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H H₀ h h₀ : E} {r B σ : ℝ} (pos : 0 < r)
    (total : H + r • h = H₀ + r • h₀) (outer : ‖H‖ = ‖H₀‖)
    (live : 0 < ‖H₀‖) (tilt : σ*‖H₀‖ ≤ |⟪H₀,h₀⟫|)
    (launch : ‖h₀‖ ≤ B) (cap : ‖h‖ ≤ B) (small : r*B^2 ≤ σ*‖H₀‖) :
    σ/2 ≤ ‖h‖ :=
  ThreeBody.SecularClock.nonradial pos total outer live tilt launch cap small

theorem paired (n : ℝ) (hn : 2 ≤ n) (f g : ℂ) :
    ∃ x y : ℂ, ((1+n)^2+1/2 : ℝ) * x + 3/2*y = f ∧
      3/2*x + ((1-n)^2+1/2 : ℝ) * y = g ∧
      n^2 * (‖x‖+‖y‖) ≤ 4*(‖f‖+‖g‖) :=
  ThreeBody.LockedClock.pair n hn f g

-- No invariant small ball or contraction assumption.
theorem locked {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ × E → E} (hol : DifferentiableOn ℂ F (Metric.ball 0 (1/8)))
    (bd : ∀ z ∈ Metric.ball 0 (1/8), ‖F z‖ ≤ 16)
    (zero : F 0 = 0) (flat : HasFDerivAt F (0 : ℂ × E →L[ℂ] E) 0)
    {q : ℂ} (small : ‖q‖ ≤ 1/262144) :
    ∃! x : E, ‖x‖ ≤ 1/262144 ∧ F (q,x) = x :=
  ThreeBody.LockedClock.disk hol bd zero flat small

end Review
