import ThreeBody.KickClock

namespace Review
open ThreeBody.Kick Complex Set

-- Supply the two perturbations and local derivative errors, but no
-- homological identities, averaged frequencies or end-to-end bounds.
private def rates (d T ω : ℝ) (u p r l : ℝ → ℂ) (z v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ p t ∧
    ‖u t‖ ≤ 2 ∧ ‖p t‖ ≤ 60 ∧ |v t^2 + 6*z t^2-1| ≤ 20*d ∧
    ‖deriv u t - T*(ω*I*u t + d*r t)‖ ≤ 512 * |T| * d^2 ∧
    ‖deriv p t - T*l t‖ ≤ 3000 * |T| * d

theorem kick_modes {d T w : ℝ} (pos : 0 ≤ d) (time : |T| * d ≤ 14)
    (hw : w^2 = 6) (a b z v : ℝ → ℝ)
    (launch : a 0 = -6/161 ∧ b 0 = 0 ∧ z 0 = 0 ∧ v 0 = 1)
    (hr : rates d T 1 (fun t => a t - I*b t)
      (fun t => plane (A (a t) (b t) (z t) (v t)) (B (a t) (b t) (z t) (v t)))
      (fun t => plane (-12/161*v t*vertical (a t) (z t) (v t))
        (radial (a t) (z t) (v t) + 6/161*z t*vertical (a t) (z t) (v t)))
      (fun t => plane (D A (a t) (b t) (z t) (v t)) (D B (a t) (b t) (z t) (v t))) z v)
    (hv : rates d T w (fun t => v t + I*w*z t)
      (fun t => axis w (Z (a t) (b t) (z t) (v t)) (V (a t) (b t) (z t) (v t)))
      (fun t => vertical (a t) (z t) (v t))
      (fun t => axis w (D Z (a t) (b t) (z t) (v t)) (D V (a t) (b t) (z t) (v t))) z v) :
    ‖a 1 - I*b 1 - exp ((T*(1-41/644*d):ℝ)*I) * (-6/161)‖ ≤ 57464*d ∧
    ‖v 1 + I*w*z 1 - exp ((T*w*(1-753/5152*d):ℝ)*I)‖ ≤ 57464*d :=
  clocks pos time hw a b z v launch hr hv

theorem kick_angle {d T : ℝ} (pos : 0 ≤ d) (time : |T| * d ≤ 14)
    (θ a b z v e g h : ℝ → ℝ)
    (launch : θ 0 = 0 ∧ b 0 = 0 ∧ z 0 = 0)
    (field : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt θ (T*(1-2*d*(a t + (33*z t^2 + 6*v t^2)/161)) + e t) t ∧
      HasDerivAt b (-T*a t + g t) t ∧ HasDerivAt z (T*v t) t ∧
      HasDerivAt v (-6*T*z t + h t) t)
    (box : ∀ t ∈ Icc (0:ℝ) 1,
      |b t| ≤ 1/4 ∧ |z t| ≤ 1/2 ∧ |v t| ≤ 11/10 ∧
      |v t^2 + 6*z t^2-1| ≤ 20*d ∧
      |e t| ≤ |T| * d^2 ∧ |g t| ≤ |T| * d ∧ |h t| ≤ 5*|T| * d) :
    |θ 1 - (1-d/14)*T| ≤ 71*d :=
  azimuth pos time θ a b z v e g h launch field box

theorem kick_join {U P Q x y z : ℂ} {δ W R : ℝ}
    (unitU : ‖U‖ = 1) (row : ‖U-P‖ ≤ δ) (next : ‖U^2-Q‖ ≤ δ)
    (cap : R ≤ 2) (start : ‖x‖ ≤ R-2*W) (nn : 0 ≤ W)
    (first : ‖y-P*x‖ ≤ W-6*δ) :
    ‖y‖ ≤ R-W ∧ (‖z-P*y‖ ≤ W-6*δ → ‖z-Q*x‖ ≤ 2*W-6*δ) :=
  ThreeBody.Kick.join unitU row next cap start nn first

end Review
