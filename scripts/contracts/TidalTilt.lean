import ThreeBody.TidalTilt
import ThreeBody.TidalFrame
import ThreeBody.TidalCycle
import ThreeBody.TidalTorus
import ThreeBody.TidalResonance
import ThreeBody.TidalGap
import ThreeBody.TidalWindow
import ThreeBody.TidalMirror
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

namespace Review.TorusReduction
open ThreeBody

theorem rank {p q r a b ν t : ℝ} (fast : p*r-q^2 ≠ 0)
    (pole : 0 < a*b) (rate : ν^2 = a*b) (time : 0 < t) :
    Matrix.det !![t*p,t*q,0; t*q,t*r,0; 0,0,t*ν] ≠ 0 :=
  TidalTorus.rank fast pole rate time

-- Check the actual conjugation equation, including the change in both
-- off-diagonal components caused by the single parameter correction.
theorem mode {l m d : ℂ} (unit : l*m = 1) (base : 1-d ≠ 0)
    (up : 1-d*m^2 ≠ 0) (dn : 1-d*l^2 ≠ 0) (a b c : ℂ) :
    let X := !![a/(1-d),b/(1-d*m^2); c/(1-d*l^2),-(a/(1-d))]
    X - d • (!![m,0;0,l] * X * !![l,0;0,m]) = !![a,b;c,-a] :=
  TidalTorus.mode unit base up dn a b c

theorem mean {l m g : ℂ} (unit : l*m = 1) (speed : g ≠ 0)
    (up : 1-m^2 ≠ 0) (dn : 1-l^2 ≠ 0) (a b c u v : ℂ) :
    let δ := a/g
    let X := !![0,(b-δ*u)/(1-m^2); (c-δ*v)/(1-l^2),0]
    X - (!![m,0;0,l] * X * !![l,0;0,m]) + δ • !![g,u;v,-g] = !![a,b;c,-a] := by
  simpa only [TidalTorus.diff, one_smul] using TidalTorus.mean unit speed up dn a b c u v

theorem loss {z w : ℂ} {γ : ℝ} (pos : 0 < γ) (hz : γ ≤ ‖z‖) (hw : γ ≤ ‖w‖) :
    ‖z⁻¹-w⁻¹‖ ≤ ‖w-z‖ / γ^2 :=
  TidalTorus.inverse_loss pos hz hw

theorem seam {X : Type*} (R : ℝ → X → X)
    (add : ∀ a b x, R a (R b x) = R (a+b) x)
    (s r u u' τ β : ℝ) (ht : 0 < τ) (clock : r = τ+u'-u) (x : X) :
    R (β*((s-r+u')/τ)) (R β x) = R (β*((s+u)/τ)) x :=
  TidalTorus.seam R add s r u u' τ β ht clock x

-- The reduction only sees momentum-preserving normal variations.
-- Require the conclusion for every nonzero vertical vector.
theorem full {E P V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F F' : P →ₗ[ℝ] E) (W W' : E →ₗ[ℝ] P) (L : P →ₗ[ℝ] P)
    (C C' : E →ₗ[ℝ] V) (U : E →ₗ[ℝ] E)
    (right : ∀ p, W (F (L p)) = p)
    (tilt : ∀ p, U (F p) = F' p) (pair : ∀ x, W' (U x) = W x)
    (faithful : ∀ y, W y = 0 → C y = 0 → y = 0)
    (normal : ∀ y, W y = 0 → ‖C' (U y)‖ = ‖C y‖) (x : E) (hx : x ≠ 0) :
    let y := x - F (L (W x))
    let y' := U x - F' (L (W' (U x)))
    W y = 0 ∧ y' = U y ∧ 0 < ‖W x‖^2 + ‖C y‖^2 ∧
      ‖W' (U x)‖^2 + ‖C' y'‖^2 = ‖W x‖^2 + ‖C y‖^2 :=
  TidalTorus.lift F F' W W' L C C' U right tilt pair faithful normal x hx

end Review.TorusReduction

namespace Review.Resonance
open ThreeBody

-- s is the large singular value, d the sum of squared eigenvalue
-- moduli, and b the modulus of the upper entry.
theorem schur {b s d : ℝ} (hs : 1 ≤ s) (hd : 2 ≤ d)
    (trace : d + b^2 = s^2 + (s⁻¹)^2) : b ≤ 2*(s-1) :=
  TidalResonance.offdiag hs hd trace

theorem powers (a b c : ℂ) (x : ℕ → ℂ) (r : ℝ) (hr : 1 ≤ r)
    (ha : ‖a‖ ≤ r) (hc : ‖c‖ ≤ r) (zero : x 0 = 0)
    (step : ∀ i, x (i+1) = a*x i + b*c^i) (n : ℕ) :
    ‖x n‖ ≤ n * ‖b‖ * r^n :=
  TidalResonance.shear a b c x r hr ha hc zero step n

-- A different error at every step. Only the product of the two
-- change-of-basis costs times the shear enters the linear term.
theorem restore {A : Type*} [NormedRing A] (a L R : A) (e u : ℕ → A)
    (n : ℕ) (C b ε S : ℝ) (hc : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (p : ∀ k ≤ n, ‖a^k‖ ≤ C*(1+k*b)) (err : ∀ i < n, ‖e i‖ ≤ ε)
    (start : u 0 = 1) (step : ∀ i < n, u (i+1) = (a + e i)*u i)
    (small : n * (C*(1+n*b)) * ε ≤ 1/2) (cost : ‖L‖*‖R‖ ≤ S) :
    ‖L * u n * R‖ ≤ 2*C*(S + n*(S*b)) := by
  refine TidalResonance.product a L R e u n C b ε S _ hc hb he ?_ err start step small cost le_rfl
  intro k hk
  exact (p k hk).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb)) hc)

theorem gain {q q' t H N : ℝ} (hq : 0 ≤ q) (hh : 0 < H)
    (hn : 1 ≤ N) (short : t*N ≤ H)
    (shift : q' ≤ Real.exp (t/(16*H))*q) :
    q' ≤ (1+1/(8*N))*q :=
  TidalResonance.gain hq hh hn short shift

end Review.Resonance

namespace Review.Gap
open ThreeBody Real

-- Start at the four archived coordinate intervals, not rounded angles.
theorem divisors {x y z w : ℝ}
    (hx : 99859998 ≤ x ∧ x ≤ 99859999) (hy : 5289684 ≤ y ∧ y ≤ 5289685)
    (hz : 29759666 ≤ z ∧ z ≤ 29759667) (hw : 95469169 ≤ w ∧ w ≤ 95469170)
    (a b m : ℤ) (len : |a| + |b| ≤ 67)
    (rel : a * (arctan (y/x) / (2*π)) + b * (1/4 + arctan (z/w) / (2*π)) = (m : ℝ)) :
    a = 0 ∧ b = 0 ∧ m = 0 :=
  TidalGap.archive hx hy hz hw a b m len rel

theorem label {α ζ r : ℝ} {M p m : ℤ} (pos : 0 < M)
    (base : M*ζ = α + p) (level : M*r = α + m) :
    (∃ l : ℤ, r = ζ + l) ↔ M ∣ m-p :=
  TidalGap.root pos base level

theorem plateau {X : Type*} (f g : X → ℝ) (c K s d : ℝ)
    (speed : 0 < c) (cost : 0 ≤ K)
    (edge : ∀ x, -s ≤ f x) (advance : ∀ x, c*d ≤ K*(g x - f x))
    (same : ¬ ∀ x, 0 < g x) :
    d ≤ K*s/c :=
  TidalGap.width f g c K s d speed cost edge advance same

end Review.Gap

namespace Review.Window
open ThreeBody Metric
open scoped NNReal

theorem projective {l r : ℂ} (unit : l*r = 1) (a b c d v w : ℂ) :
    w - l^2*v = l*(b+a*v-d*w-c*v*w) ↔
      ((r+d)+c*v)*w = (l+a)*v+b := by
  have nz : l ≠ 0 := left_ne_zero_of_mul (unit.trans_ne one_ne_zero)
  rw [← sub_eq_zero, TidalWindow.disk unit, mul_eq_zero, or_iff_right nz, sub_eq_zero]

-- The boundary solve must work even if the quotient has interior poles.
theorem arc {z d e f g : ℂ} (h : ‖z‖ = 1) (hd : ‖d‖ = 1)
    {s : ℝ} (hs : 0 < s) (small : 2*s ≤ 1)
    (angle : ‖e‖ = Real.exp (-(2*s*z.im))) (apart : d ≠ e)
    (eq : (d-e)*f = (1-z^2)*g) : ‖f‖ ≤ 2*‖g‖/s :=
  TidalWindow.circle h hd hs small (norm_nonneg _) angle apart eq le_rfl

theorem quotient (f E g : ℂ → ℂ) {d : ℂ} (hd : ‖d‖ = 1)
    {s B : ℝ} (hs : 0 < s) (small : 2*s ≤ 1) (hb : 0 ≤ B)
    (hol : DiffContOnCl ℂ f (ball 0 1))
    (angle : ∀ z, ‖z‖ = 1 → ‖E z‖ = Real.exp (-(2*s*z.im)))
    (apart : ∀ z, ‖z‖ = 1 → d ≠ E z)
    (eq : ∀ z, ‖z‖ = 1 → (d-E z)*f z = (1-z^2)*g z)
    (bound : ∀ z, ‖z‖ = 1 → ‖g z‖ ≤ B)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖f w‖ ≤ 2*B/s :=
  TidalWindow.division f E g hd hs small hb hol angle apart eq bound
    (subset_closure (by simpa [mem_ball] using hw))

theorem finite {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {q L : ℝ≥0} (ht : ContractingWith q T)
    {c : X → ℂ} (hc : LipschitzWith L c) (x y : X) (hy : T y = y) :
    c y ≠ 0 ↔ ∃ n : ℕ, L * (dist x (T x) * (q:ℝ)^n / (1-q)) < ‖c (T^[n] x)‖ := by
  rw [ht.fixedPoint_unique hy]
  exact TidalWindow.detect ht hc x

theorem measure {X : Type*} [MetricSpace X] {T : X → X} {q : ℝ≥0}
    (ht : ContractingWith q T) {c : X → ℂ} (hc : LipschitzWith 1 c)
    (x y : X) (hy : T y = y) (v : ℂ) {err res total : ℝ}
    (readout : dist v (c x) ≤ err) (step : dist x (T x) ≤ res)
    (jump : Real.pi * ‖c y‖ ≤ total) :
    Real.pi * (‖v‖ - err - res / (1-q)) ≤ total :=
  TidalWindow.length ht hc x y hy v readout step Real.pi_pos.le jump

end Review.Window

namespace Review.Mirror
open ThreeBody MeasureTheory Set
open scoped ComplexConjugate

theorem adapted {R : Type*} [Ring R] (s h g k a b r t : R)
    (ss : s*s = 1) (hg : h*g = 1) (rev : a*g = k*b) (rot : s*r = t*s) :
    h*(1+g*s) = (1+h*s)*s ∧
    a*(1+g*s) - (1+k*s)*r = a-r + k*(b-t)*s :=
  TidalMirror.frame s h g k a b r t ss hg rev rot

theorem jump {w : ℂ} (line : ‖w‖ = 1) (apart : conj w ≠ w) :
    let j := (Complex.log ((1+conj w)/(1-conj w)) - Complex.log ((1+w)/(1-w))) /
      (Real.pi * Complex.I)
    j = 1 ∨ j = -1 :=
  TidalMirror.sign line apart

theorem parity {v : ℝ} {j k : ℤ} (lo : j < 2*v-k) (hi : 2*v-k < j+1) :
    0 < (-1:ℝ)^j * (-1:ℝ)^k * Real.sin (2*v*Real.pi) :=
  TidalMirror.parity lo hi

theorem length {G : Set ℝ} (hg : MeasurableSet G) (sub : G ⊆ Ioc (-1) 1)
    (w : ℝ → ℂ) (line : ∀ x ∈ G, ‖w x‖ = 1) (apart : ∀ x ∈ G, conj (w x) ≠ w x)
    (mem : MemLp (G.indicator (TidalMirror.jump ∘ w)) 2 (volume.restrict (Ioc (-1) 1))) :
    ∑' n : ℤ, 2 * ‖fourierCoeffOn (by norm_num : (-1:ℝ) < 1)
      (G.indicator (TidalMirror.jump ∘ w)) n‖^2 = volume.real G :=
  (TidalMirror.width hg sub w line apart mem).tsum_eq

theorem partialWidth (a b c : ℤ → ℂ) (S : Finset ℤ) {L τ B : ℝ}
    (split : ∀ n, c n = a n + b n)
    (full : HasSum (fun n => 2 * ‖c n‖^2) L)
    (rare : HasSum (fun n => 2 * ‖b n‖^2) τ)
    (low : Summable (fun n => ‖a n‖^2))
    (tail : (∑' n : {i // i ∉ S}, ‖a n‖^2) ≤ B) :
    let p := ∑ n ∈ S, 2 * ‖c n‖^2
    p ≤ L ∧ L ≤ p + 4*B + 2*τ :=
  TidalMirror.truncation a b c S split full rare low tail

end Review.Mirror
