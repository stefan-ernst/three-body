import ThreeBody.TidalTilt

namespace Review.TidalTilt
open ThreeBody ThreeBody.EndpointDiscovery.Phase.Eccentric Real

noncomputable section
-- TB-179. In the physical clock of the rational launch, compare both
-- tilt columns in the same inertial frame on the two sides of periapsis.
def R (t : ℝ) := 1 - 3/5 * cos (timeMap.symm t)
def Z (t x y : ℝ) := (cos (timeMap.symm t) - 3/5)*x + sin (timeMap.symm t)*y
def W (t x y : ℝ) := (-sin (timeMap.symm t)*x + cos (timeMap.symm t)*y) / R t

theorem physical (x y t : ℝ) :
    HasDerivAt (fun u => Z u x y) (W t x y) t ∧
    HasDerivAt (fun u => W u x y) (-Z t x y / R t^3) t :=
  TidalTilt.jacobi x y t

theorem signed (x y t : ℝ) :
    (4/5 * Z t x y / R t)^2 +
      (R t * W t x y - (3/5 * sin (timeMap.symm t) / R t) * Z t x y)^2 =
    (4/5*x)^2 + y^2 :=
  TidalTilt.energy (timeMap.symm t) x y

-- The lower bound precedes every subdivision and every choice of form.
theorem loss :
    ∃ L : ℝ, 1 < L ∧ ∀ (m : ℕ) (G : ℝ → ℝ → ℝ → ℝ) (D : ℝ),
      let Q := fun t x y => G ((R t)⁻¹ ^ 3) (Z t x y) (W t x y)
      0 < m → 0 ≤ D →
      (∀ x y, 0 < x → 0 < Q 0 x y) →
      (∀ c x y, Q 0 (c*x) (c*y) = c^2 * Q 0 x y) →
      (∀ t x y, Q (t + 3/4/m) x y ≤ D * Q t x y) →
      L ≤ D^m :=
  TidalTilt.short_step

end
end Review.TidalTilt
