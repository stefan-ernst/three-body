import ThreeBody.PairClock

namespace Review.PairClock
open ThreeBody

theorem clock {μ r : ℝ} (hm : 0 < μ) (hr : 0 < r) (v : V3) :
    (dot (r • v) (r • v) + r^2) / (2*μ) =
      r * (1 + (2*(dot v v/2 - μ/r)+1)*r/(2*μ)) :=
  ThreeBody.PairClock.factor hm hr v

theorem positive {μ : ℝ} (hm : 0 < μ) (r : ℝ) (w : V3) :
    r^2/(2*μ) ≤ (dot w w+r^2)/(2*μ) :=
  ThreeBody.PairClock.floor hm r w

theorem newton {m : Body → ℝ} {I : Set ℝ} {x v : Path 3} {a b i j : Body}
    {τ : ℝ → ℝ} {s g : ℝ} (h : Solves m I x v) (ht : τ s ∈ I)
    (ab : a ≠ b) (dt : HasDerivAt τ g s) (ij : i ≠ j) (k : Fin 3) :
    let R := fun u => separation (x (τ u) a) (x (τ u) b)
    let W := fun u (l : Body) => R u • v (τ u) l
    let D := fun u => separation (x (τ u) i) (x (τ u) j)
    ∃ dx dl dw : ℝ,
      HasDerivAt (fun u => x (τ u) i k) dx s ∧ HasDerivAt D dl s ∧
      HasDerivAt (fun u => W u i k) dw s ∧
      R s * dx = g * W s i k ∧
      R s * D s * dl = g * dot (x (τ s) j-x (τ s) i) (W s j-W s i) ∧
      R s ^ 3 * dw = g * (dot (x (τ s) b-x (τ s) a) (W s b-W s a) * W s i k +
        R s ^ 4 * accel m (x (τ s)) i k) :=
  ThreeBody.PairClock.pull h ht ab dt i j ij k

theorem embedded {r u b x v : ℝ → ℝ} {μ f p q s : ℝ} (hr : 0 < r s)
    (dr : HasDerivAt r (u s) s)
    (du : HasDerivAt u (r s * b s - μ + r s*p) s)
    (db : HasDerivAt b (2*q - 2*μ*u s/r s^2) s)
    (dx : HasDerivAt x (r s*v s) s)
    (dv : HasDerivAt v (r s*f - μ*x s/r s^2) s) :
    let h := fun t => b t / 2 - μ/r t
    let A := fun t => (b t - μ/r t)*x t - u t*v t
    HasDerivAt h q s ∧
    HasDerivAt A (2*q*x s - p*(r s*v s) - r s*u s*f) s ∧
    HasDerivAt (fun t => r t*v t) (2*h s*x s - A s + r s^2*f) s ∧
    HasDerivAt u (2*h s*r s + μ + r s*p) s :=
  ThreeBody.PairClock.oscillator hr dr du db dx dv

theorem cleared {D P : ℝ → ℝ} {s d p y z : ℝ} (hD : HasDerivAt D d s)
    (hP : HasDerivAt P p s) (nz : D s ≠ 0) :
    HasDerivAt (fun t => D t * (y+(t-s)*z) - P t)
      (D s * (z - (p*D s-P s*d)/D s^2) + d * (y-P s/D s)) s :=
  ThreeBody.PairClock.linearize hD hP nz

theorem stop {t fit : ℝ → ℝ} {S u v T ε Δ : ℝ} (hS : 0 ≤ S)
    (hu : 0 ≤ u) (huv : u ≤ v) (target : t S = T)
    (mono : MonotoneOn fit (Set.Icc 0 v))
    (close : ∀ z ∈ Set.Icc (0 : ℝ) (min S v), |fit z - t z| ≤ ε)
    (step : ∀ z ∈ Set.Icc u (min S v), t z - t u ≤ Δ)
    (low : fit u < T-ε) (high : T-ε ≤ fit v) (he : 0 ≤ ε) :
    u < S ∧ T - t u ≤ Δ+2*ε :=
  ThreeBody.PairClock.bracket hS hu huv target mono close step low high he

end Review.PairClock
