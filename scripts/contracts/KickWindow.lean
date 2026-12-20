import ThreeBody.KickWindow
import ThreeBody.KickDrift
import ThreeBody.KickSpectrum

namespace Review.IsoscelesJets
open ThreeBody Set

theorem kick_shell {r u z w d e : ℝ} (he : 0 < e) (small : e ≤ 1/4)
    (hr : 0 < r) (hd : 0 < d) (leg : d^2 = r^2+z^2)
    (energy : u^2+w^2/21+(1-1/r)^2+4/7*(1/r-1/d) ≤ e^2/21) :
    |r-1| ≤ 2*e ∧ |u| ≤ e ∧ |z| ≤ 2*e ∧ |w| ≤ e :=
  KickWindow.shell he small hr hd leg energy

theorem kick_rotation (r a b u z w e : ℝ) (ra : r*a = 1) (leg : (r^2+z^2)*b^2 = 1)
    (level : e^2 = 21*u^2+w^2+21*(1-a)^2+12*(a-b)) :
    a^2 - (1-e^2/14) - 2*(a^3-5/7*a^2-2/7*r*b^3) - (w^2-6*z^2*b^3)/14 =
      (a-1)^2*(1/2-2*a) + 3/2*u^2 +
      (-12*(a-1)*(a-b)+(12-9*r)*(a-b)^2+(3*r^2-4*r)*(a-b)^3)/7 :=
  KickWindow.clock r a b u z w e ra leg level

-- No product guard supplied, even on complex starts.
theorem kick_modes (x y a b c : Fin 2 → ℝ → ℂ) {T A B L δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (budget : T*(2*B*δ) ≤ 1)
    (ix : ∀ i, ‖x i 0‖ ≤ A) (iy : ∀ i, ‖y i 0‖ ≤ A)
    (dx : ∀ i t, t ∈ Icc 0 T → HasDerivAt (x i) (a i t*x i t+b i t) t)
    (dy : ∀ i t, t ∈ Icc 0 T → HasDerivAt (y i) (-a i t*y i t+c i t) t)
    (box : ∀ i t, t ∈ Ico 0 T → ‖x i t‖ ≤ B ∧ ‖y i t‖ ≤ B)
    (rem : ∀ i t, t ∈ Ico 0 T → ‖b i t‖ ≤ δ ∧ ‖c i t‖ ≤ δ)
    (rate : ∀ t, t ∈ Ico 0 T → (∀ i, ‖x i t*y i t‖ ≤ A^2+1) → ∀ i, ‖a i t‖ ≤ L) :
    ∀ i t, t ∈ Icc 0 T → ‖x i t*y i t‖ ≤ A^2+1 ∧
      ‖x i t‖ ≤ gronwallBound A L δ t ∧ ‖y i t‖ ≤ gronwallBound A L δ t :=
  KickWindow.modes hA hB hδ budget ix iy dx dy box rem rate

open Metric NormedSpace

-- Even a date-dependent overflow constant suffices for exact low orders.
theorem kick_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (f g : ℝ → ℂ → E) (q : ℕ) {C : ℝ}
    (eqn : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall (0:ℂ) 1,
      HasDerivAt (fun s => f s z) (A (f t z) + g t z) t)
    (overflow : ∀ t ∈ Ico (0:ℝ) 1, ∀ z ∈ closedBall (0:ℂ) 1, ‖g t z‖ ≤ C*‖z‖^q)
    (hol : AnalyticOnNhd ℂ (f 1) (closedBall 0 1))
    (poly : AnalyticOnNhd ℂ (fun z => exp A (f 0 z)) (closedBall 0 1))
    (n : ℕ) (hn : n < q) :
    iteratedDeriv n (f 1) 0 = iteratedDeriv n (fun z => exp A (f 0 z)) 0 :=
  KickWindow.section_jet A f g q eqn overflow hol poly n hn

theorem kick_ladder {R : Type*} [NormedRing R] (U V : ℕ → R) (n : ℕ) {M δ : ℝ}
    (hm : 1 ≤ M) (hd : 0 ≤ δ) (small : (2*M+2)^n*δ ≤ 1)
    (cap : ∀ j < n, ‖U j‖ ≤ M) (exactSq : ∀ j < n, U (j+1) = U j*U j)
    (start : ‖V 0-U 0‖ ≤ δ) (step : ∀ j < n, ‖V (j+1)-V j*V j‖ ≤ δ) :
    ‖V n-U n‖ ≤ (2*M+2)^n*δ :=
  KickWindow.squares U V n hm hd small cap exactSq start step

theorem kick_links {S : Set (Fin 6 → ℝ)} {F P Q : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {x y z : Fin 6 → ℝ} {s L : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ L)
    (hx : x ∈ S) (hy : y ∈ S) (stay : ∀ u ∈ S, F u ∈ S)
    (gain : ∀ u ∈ S, ∀ v ∈ S, dist (F u) (F v) ≤ L*dist u v)
    (fit : ∀ u ∈ S, dist (P u) (F u) ≤ s)
    (next : dist (Q x) (F (F x)) ≤ s)
    (a : dist (P x) y ≤ 37*s) (b : dist (P y) z ≤ 37*s) :
    dist (Q x) z ≤ 40*(L+1)*s :=
  KickWindow.join hs hl hx hy stay gain fit next a b

-- A barrier is only assumed for every m-th return.
theorem captured {E : Type*} (F : E → E) (U : Set E) (x : E) (m : ℕ) (hm : 0 < m)
    (I : E → ℝ) {δ : ℝ} (inside : x ∈ U)
    (barrier : ∀ y ∈ U, F^[m] y ∈ U)
    (width : ∀ y ∈ U, |I y-I x| ≤ 3*δ)
    (short : ∀ y ∈ U, ∀ j < m, |I (F^[j] y)-I y| ≤ δ) (n : ℕ) :
    |I (F^[n] x)-I x| ≤ 4*δ :=
  KickDrift.trap F U x m hm I inside barrier width short n

theorem frequency {z b : ℝ → ℂ} {v : ℝ → ℝ} {T ω A δ : ℝ}
    (hδ : 0 ≤ δ)
    (eqn : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt z
      ((T:ℂ) * (v s * Complex.I * z s + b s)) s)
    (size : ∀ s ∈ Icc (0:ℝ) 1, ‖z s‖ ≤ A)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, |v s-ω| ≤ δ)
    (err : ∀ s ∈ Icc (0:ℝ) 1, ‖b s‖ ≤ δ) :
    ‖z 1 - Complex.exp (((T*ω : ℝ) : ℂ)*Complex.I)*z 0‖ ≤ |T| * (δ*A+δ) :=
  KickDrift.frozen hδ eqn size rate err

noncomputable def quartic (x y : ℝ) := 3/2*x^2 + 123/46*x*y + 2259/736*y^2

theorem azimuth {T h A M : ℝ} {θ B x y J : ℝ → ℝ}
    (hh : 0 ≤ h) (initial : θ 0 = 0)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => θ t - B t) (T*(1-2*h-J s)) s)
    (thin : ∀ s ∈ Icc (0:ℝ) 1, x s ∈ Icc 0 (2*h) ∧ y s ∈ Icc 0 (2*h) ∧
      x s ≤ A*h^2 ∧ |y s-h| ≤ A*h^2)
    (energy : ∀ s ∈ Icc (0:ℝ) 1, |x s+y s-quartic (x s) (y s)-h| ≤ M*h^3)
    (action : ∀ s ∈ Icc (0:ℝ) 1, |J s-(x s+y s-2*quartic (x s) (y s))| ≤ M*h^3) :
    |θ 1 - T*(1-3*h+2259/736*h^2)| ≤ |B 1-B 0| + |T| * ((20*A+2*M)*h^3) :=
  KickDrift.angle hh initial rate thin energy action

open Real
theorem nearby {v d dd θ : ℝ → ℝ} {a h T D : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ T)
    (dv : ∀ s ∈ Icc (-a) a, HasDerivAt v (d s) s)
    (ddv : ∀ s ∈ Icc (-a) a, HasDerivAt d (dd s) s)
    (bend : ∀ s ∈ Icc (-a) a, dd s ≤ -8*h^2)
    (fit : ∀ s ∈ Icc (-a) a, |θ s-T*v s| ≤ D + T*h^2*a^2) :
    ∃ b ∈ ({-a,a} : Set ℝ), 2*T*h^2*a^2-2*D ≤ θ 0-θ b :=
  KickDrift.local_gap ha ht dv ddv bend fit

theorem bad_date (f : ℕ → ℝ) (m L : ℕ)
    (turn : f m + 2*π ≤ f (m+L))
    (step : ∀ i ∈ Ico m (m+L), f (i+1)-f i ≤ 1/2) :
    ∃ i ∈ Icc m (m+L), cos (f i) ≤ -1/2 :=
  KickDrift.miss f m L turn step

-- One projected polynomial after positive denominator clearing.
theorem full_turns {n : ℕ} {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (cont : ContinuousOn f (Icc 0 b)) (init : f 0 = 0) (last : n*(2*π) ≤ f b)
    (P : Polynomial ℝ) (yes : ∀ x ∈ Icc 0 b, cos (f x) = 1 → 0 ≤ P.eval x)
    (no : ∀ x ∈ Icc 0 b, cos (f x) = -1 → P.eval x < 0) : n ≤ P.natDegree := by
  classical
  simpa using KickDrift.degree hb cont init last {P} (fun x => 0 ≤ P.eval x)
    (fun _ _ h => (h P (by simp)).mp) yes (fun x hx e => (no x hx e).not_ge)

-- R17d. Allow all normalized masses and any quadratic irrational
-- vertical rate in the indicated range. The jet inequalities and
-- the label bounds must still be established on paper.
theorem accelerations (μ r d z : ℝ) (hr : 0 < r) (hd : 0 < d) (hμ : μ < 1) :
    let m := 4*(1-μ)
    let c := μ/(2*m+μ)
    let du := 1/r^3 - (1-μ)/r^2 - μ*r/d^3
    let dw := -(8-7*μ)*z/d^3
    du - 1/r^3 = m*(-2*r)/(2*r)^3 - μ*r/d^3 ∧
    -c*dw = μ*z/d^3 ∧ (1-c)*dw = -2*m*z/d^3 :=
  KickSpectrum.forces μ r d z hr hd hμ

theorem cubic_start {C D r : ℝ} (hc : 0 < C) (hd : 1 ≤ D) (hr : 0 < r)
    (small : 16*C*D^2*r^2 ≤ 1) (u z g : ℕ → ℝ)
    (u0 : u 0 = 0) (z0 : z 0 = 0)
    (step : ∀ j, u j ≤ r → 0 ≤ u j → 0 ≤ z j →
      g j ≤ C*r^3 ∧ 0 ≤ u (j+1) ∧ 0 ≤ z (j+1) ∧
      u (j+1) ≤ 4*D*(g j + D/r*u j*z j) ∧
      z (j+1) ≤ g j + D/r*u j*z j) (n : ℕ) :
    u n ≤ 8*D*C*r^3 ∧ z n ≤ 2*C*r^3 :=
  (KickSpectrum.jet_budget hc hd hr small u z g u0 z0 step n).2.2

theorem square_zero (x y : Fin 2 → ℂ) (B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (v : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    let d := fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) => fun i => w.1 i*y i + x i*w.2 i
    let S := fun w => (fun i => x i * B (d w) i, fun i => -y i * B (d w) i)
    S (S v) = 0 :=
  KickSpectrum.nilpotent x y B v

theorem inverse_residual {A : Type*} [NormedRing A] (P Q P' Q' L : A)
    (left : ‖1-Q*P‖ ≤ 1/2) :
    ‖Q'+Q*L‖ ≤ 2*‖Q‖*(‖P'*Q+P*Q'‖ + ‖P'-L*P‖*‖Q‖ + 2*‖L‖*‖1-P*Q‖) :=
  KickSpectrum.adjoint P Q P' Q' L left

theorem angle_primitive {p q : ℤ} {w : ℝ} {ι : Type*}
    (s : Finset ι) (a b : ι → ℤ) (c : ι → ℂ)
    (irr : Irrational w) (hw : |w| ≤ 3) (hq : 0 < q) (sq : q*w^2 = (p:ℝ))
    {D x y δ : ℝ} (nz : ∀ i ∈ s, a i ≠ 0 ∨ b i ≠ 0)
    (len : ∀ i ∈ s, |(a i:ℝ)|+|(b i:ℝ)| ≤ D)
    (hx : |x-1| ≤ δ) (hy : |y-w| ≤ δ) (small : 6*q*D^2*δ ≤ 1) (t : ℝ) :
    let f := fun i => (a i:ℝ)*x + b i*y
    ‖∑ i ∈ s, c i * (Complex.exp (↑(f i*t) * Complex.I) - 1) /
      (↑(f i) * Complex.I)‖ ≤ 12*q*D*∑ i ∈ s, ‖c i‖ :=
  KickSpectrum.clock s a b c irr hw hq sq nz len hx hy small t

end Review.IsoscelesJets
