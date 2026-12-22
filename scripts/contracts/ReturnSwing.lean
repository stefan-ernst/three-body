import ThreeBody.ReturnSwing

namespace Review.ReturnSwing
open Set Topology ThreeBody

theorem transfer {q p X V : ℝ → V3} {t μ : ℝ} (z u : V3)
    (star : 0 < length3 (q t)) (apart : 0 < length3 (q t-z))
    (dx : ∀ k, HasDerivAt (fun s => q s k) (p t k + μ*(p t k+u k)) t)
    (dp : ∀ k, HasDerivAt (fun s => p s k)
      (-q t k / length3 (q t)^3 + μ*(z k-q t k)/length3 (q t-z)^3) t)
    (sameX : X t = q t) (sameV : V t = p t)
    (dX : ∀ k, HasDerivAt (fun s => X s k) (p t k) t)
    (dV : ∀ k, HasDerivAt (fun s => V s k) (-q t k / length3 (q t)^3) t) :
    ∃ a : ℝ, HasDerivAt (fun s => dot (p s) (p s)/2 - (length3 (q s))⁻¹) (-μ*a) t ∧
      HasDerivAt (fun s => dot (V s+u) (V s+u)/2 - (length3 (X s-z))⁻¹) a t :=
  ThreeBody.ReturnSwing.exchange z u star apart dx dp sameX sameV dX dV

theorem restoring {R u : ℝ → ℝ} {T ψ c : ℝ} {S : Set ℝ}
    (ht : 0 < T) (hc : 0 < c) (hs : S ∈ 𝓝 ψ)
    (dr : ∀ t, HasDerivAt R (2*u t) t) (hu : Continuous u)
    (bound : ∀ t, |u t| ≤ 1)
    (gap : ∀ x ∈ S, ∀ t, c ≤ Real.sqrt (R t + R (t-x)))
    (opposite : ∀ t ∈ Ioc 0 T, u t * u (t-ψ) ≤ 0)
    (strict : ∃ t ∈ Icc 0 T, u t * u (t-ψ) < 0) :
    ∃ a < 0, HasDerivAt
      (fun x => ∫ t in (0:ℝ)..T, u t / (Real.sqrt (R t + R (t-x)))^3) a ψ :=
  ThreeBody.ReturnSwing.curvature ht hc hs dr hu bound gap opposite strict

theorem clock {P a b dt dl₁ dl₂ du₁ du₂ : ℝ}
    (l₁ : dl₁ = dt-3*P*a) (l₂ : dl₂ = dt-3*P*b)
    (fixed : (du₁+P*a+du₂+P*b)/2 + P*(a+b)/2 = 0) :
    dl₁-dl₂ = -3*P*(a-b) ∧ (du₁+du₂)/2 = -P*(a+b) :=
  ThreeBody.ReturnSwing.phases l₁ l₂ fixed

theorem energy {B ψ D : ℝ → ℝ} {t P f : ℝ}
    (hB : HasDerivAt B f (ψ t)) (hψ : HasDerivAt ψ (-3*P*D t) t)
    (hD : HasDerivAt D (-2*f) t) :
    HasDerivAt (fun s => 3*P/4 * D s^2 - B (ψ s)) 0 t :=
  ThreeBody.ReturnSwing.invariant hB hψ hD

theorem budget (A Q : ℕ → ℝ) (n : ℕ) {ε L C : ℝ}
    (he : 0 ≤ ε) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (slow : ∀ i < n, A (i+1) ≤ A i + C*ε^2)
    (fast : ∀ i < n, Q (i+1) ≤ Q i + ε*L*A i + C*ε^2) :
    A n ≤ A 0 + n*C*ε^2 ∧
    Q n ≤ Q 0 + n*ε*L*A 0 + n*C*ε^2 + (n:ℝ)^2/2*L*C*ε^3 :=
  ThreeBody.ReturnSwing.shear A Q n he hl hc slow fast

end Review.ReturnSwing
