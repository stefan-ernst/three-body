import ThreeBody.CoOrbital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Review.CoOrbital

-- R30-H §2: coefficients at I=0, g=π/4. The two g derivatives
-- have been divided by I e². Computing the averages is on paper.
theorem secular {G e : ℝ} (pos : 0 < G) (small : G ≤ 1) :
    7 / (4*(1+G)^2) *
      ((-(7/8)*(5*(1+e^2/2)+G^2) + 2*(-31/32-25*e^2/64))/G^6) -
      7 / (4*G) * (-49 / (64*G^5)) < 0 :=
  ThreeBody.CoOrbital.drift (e := e) pos small rfl rfl rfl rfl

theorem energy {C X Y W : ℝ → ℝ} {t ε d u v b : ℝ}
    (hc : HasDerivAt C d t)
    (hx : HasDerivAt X (-6*ε⁻¹*Y t + u) t)
    (hy : HasDerivAt Y (-C t*ε⁻¹*X t + v) t)
    (hw : HasDerivAt W b t) :
    HasDerivAt (fun s => -C s * X s ^ 2 + 6 * Y s ^ 2 + W s)
      (-d * X t ^ 2 - 2*C t*X t*u + 12*Y t*v + b) t :=
  ThreeBody.CoOrbital.guard hc hx hy hw

theorem samples {n r m : ℕ} (x θ : Fin n → Fin m → ℝ)
    (u : Fin n → Fin r → ℝ) (v : Fin r → Fin m → ℝ)
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) (hm : 0 < m)
    (gap : ((n:ℝ)+1)*(δ+ε) < 1/2)
    (orth : ∀ i j, ∑ k, Real.cos (θ i k) * Real.cos (θ j k) =
      if i = j then (m:ℝ)/2 else 0)
    (freeze : ∀ i k, |x i k - Real.cos (θ i k)| ≤ δ)
    (fit : ∀ i k, |(∑ a, u i a * v a k) - x i k| ≤ ε) : n ≤ r :=
  ThreeBody.CoOrbital.bins (Matrix.of x) (Matrix.of fun i k => Real.cos (θ i k))
    (Matrix.of u) (Matrix.of v) hd he hm gap (fun _ _ => Real.abs_cos_le_one _) orth freeze fit

end Review.CoOrbital
