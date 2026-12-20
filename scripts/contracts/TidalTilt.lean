import ThreeBody.TidalTilt
import ThreeBody.TidalFrame
import ThreeBody.TidalCycle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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

namespace Review.TidalFrame
open ThreeBody

-- Compare adjacent relative positions and velocities, including the
-- third edge. A collinear configuration is permitted.
theorem signed_edges {ι : Type*} (d e v w p q u z : ι → ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hs : d+e ≠ 0) :
    let agree := fun (x y a b : ι → ℝ) =>
      (∀ i j, x i*x j = a i*a j) ∧
      (∀ i j, y i*x j + x i*y j = b i*a j + a i*b j)
    agree d v p u → agree e w q z → agree (d+e) (v+w) (p+q) (u+z) →
    (d = p ∧ e = q ∧ v = u ∧ w = z) ∨
    (d = -p ∧ e = -q ∧ v = -u ∧ w = -z) :=
  TidalFrame.triangle hd he hs

theorem conserved {x y p q z w u v : ℝ → ℝ} {a b c t : ℝ}
    (dx : HasDerivAt x (p t) t) (dy : HasDerivAt y (q t) t)
    (dp : HasDerivAt p (a*x t + b*y t) t) (dq : HasDerivAt q (b*x t + c*y t) t)
    (dz : HasDerivAt z (u t) t) (dw : HasDerivAt w (v t) t)
    (du : HasDerivAt u (a*z t + b*w t) t) (dv : HasDerivAt v (b*z t + c*w t) t) :
    HasDerivAt (fun s => x s*u s + y s*v s - (p s*z s + q s*w s)) 0 t :=
  TidalFrame.wronskian dx dy dp dq dz dw du dv

-- Use a weight R independent of subdivision. F, F' are the transported
-- rigid tilts. A and A' extract the respective coefficients. The pairing
-- W also reads the two remaining coordinates on the complement B.
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem one_step (F F' B : P →L[ℝ] E) (A W A' W' : E →L[ℝ] P) (U : E →L[ℝ] E)
    (N R : ℝ) (hn : 1 ≤ N) (hr : 0 < R)
    (span : ∀ x, ∃ a b, x = F a + B b)
    (read : ∀ a b, A (F a + B b) = a)
    (dual : ∀ b, W (B b) = b)
    (transport : ∀ a, U (F a) = F' a) (left : ∀ a, A' (F' a) = a)
    (pairing : ∀ x, W' (U x) = W x)
    (shear : ∀ b, ‖A' (U (B b))‖ ≤ R/(64*N)*‖b‖)
    (spin : ∀ a, R * ‖W (F a)‖ ≤ ‖a‖) (x : E) (hx : x ≠ 0) :
    0 < ‖A x‖^2 + (R*‖W x‖)^2 ∧
    ‖A' (U x)‖^2 + (R*‖W' (U x)‖)^2 ≤
      (1+1/(8*N)) * (‖A x‖^2 + (R*‖W x‖)^2) := by
  refine ⟨TidalFrame.positive F B A W span read dual hr hx, ?_⟩
  have np : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have scale : 64*(R/(64*N))*N = R := by field_simp
  have bound := TidalFrame.gain F B A W A' W' U hn (C := R/(64*N)) (by positivity)
    span read dual (fun a => by rw [transport,left]) pairing shear
    (by rw [scale]; exact spin) x
  rwa [scale] at bound

end Review.TidalFrame

namespace Review.TidalCycle
open ThreeBody
open scoped RealInnerProductSpace

theorem slopes (x y z : ℝ) (hx : x < -0.223) (hy : 0.603 < y)
    (hz : -0.062 < z) (hz' : z < -0.061) :
    -6 < x⁻¹ ∧ -6 < y⁻¹ ∧ -18 < z⁻¹ ∧ z⁻¹ < -15 :=
  TidalCycle.margins hx hy hz hz'

variable {E P : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

-- At the marked phase the two independent measured responses give
-- the complementary quadratic form in the limit of vanishing spin.
theorem limit (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] E)
    (F B : P →ₗ[ℝ] E) (D : P →ₗ[ℝ] P)
    (skew : ∀ x y, ω x y = -ω y x)
    (dual : ∀ a b, ω (F a) (B b) = ⟪a,b⟫)
    (turn : ∀ b, M (B b) = B b + F (D b)) (b : P) :
    -ω (B b) (M (B b)) = ⟪D b,b⟫ :=
  TidalCycle.shear ω M F B D skew dual turn b

-- M and M' are the forward period maps at the two ends of a single
-- signed step U. No inequality tying angular momentum to N is supplied.
theorem weighted (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M M' U : E →ₗ[ℝ] E)
    (F B : P →ₗ[ℝ] E) (A A' W W' : E →ₗ[ℝ] P) (c r R N : ℝ)
    (hr : 0 < R) (hn : 1 ≤ N) (lo : -18 ≤ r) (hi : r ≤ -15)
    (skew : ∀ x y, ω x y = -ω y x)
    (cycle : ∀ x y, ω (M x) (M y) = ω x y)
    (symp : ∀ x y, ω (U x) (U y) = ω x y)
    (turn : ∀ x, M' (U x) = U (M x)) (pair : ∀ x, W' (U x) = W x)
    (span : ∀ x, ∃ a b, x = F a + B b)
    (read : ∀ a b, A (F a + B b) = a)
    (transport : ∀ a, A' (U (F a)) = a)
    (rows : ∀ a x, ω (F a) x = ⟪a, W x⟫)
    (dual : ∀ b, W (B b) = b)
    (forward : ∀ a, M (F a) = F (c • a + r • W (F a)))
    (back : ∀ a, M (F (c • a - r • W (F a))) = F a)
    (test : ∀ b, -6*‖b‖^2 ≤ -ω (B b) (M (B b)))
    (bound : ∀ b, ‖A' (U (B b))‖ ≤ R/(64*N)*‖b‖) (x : E) (hx : x ≠ 0) :
    let Q := -ω x (M x) + 32 * ‖W x‖^2
    let Q' := -ω (U x) (M' (U x)) + 32 * ‖W' (U x)‖^2
    Q' = Q ∧ 9*‖W x - W (F (A x))‖^2 + 14*‖W x‖^2 ≤ Q ∧
      0 < ‖A x‖^2 + R^2*Q ∧
      ‖A' (U x)‖^2 + R^2*Q' ≤ (1+1/(8*N)) * (‖A x‖^2 + R^2*Q) :=
  by
    refine ⟨TidalCycle.slide ω M M' U W W' symp turn pair x, ?_,
      TidalCycle.certified ω M M' U F B A A' W W' c r R N hr hn lo hi skew cycle symp
        turn pair span read transport rows dual forward back test bound x hx⟩
    obtain ⟨a,b,rfl⟩ := span x
    have h : W (F a + B b) - W (F (A (F a + B b))) = b := by
      rw [read, map_add, dual, add_sub_cancel_left]
    rw [h]
    exact TidalCycle.lower (test b)
      (TidalCycle.split ω M F B W c r skew cycle rows dual forward back a b)
      (sq_nonneg _) (sq_nonneg _) lo hi

end Review.TidalCycle
