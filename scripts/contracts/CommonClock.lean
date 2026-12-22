import ThreeBody.CommonClock

namespace Review.CommonClock
open ThreeBody
open ThreeBody.CommonClock

variable {m : Body → ℝ} {I : Set ℝ} {x v : Path 3} {s t : ℝ}

theorem nonnegative (h : ∀ i, 0 < m i) (b : ℝ) (w : Triple) :
    b^2/2 ≤ b^2/2 + (∑ i, m i / 2 * dot (w i) (w i)) / weight m :=
  ThreeBody.CommonClock.floor h b w

theorem fitted (h : ∀ i, 0 < m i) (v : Triple) :
    let b := (1/2 + kin m v / weight m)⁻¹
    b^2/2 + kin m (fun i => b • v i) / weight m = b :=
  on_graph h v

theorem lengths (H : Solves m I x v) (ho : IsOpen I) (hc : IsPreconnected I)
    (hs : s ∈ I) (ht : t ∈ I) :
    (scale m (v t))⁻¹ = 1/2 + (energy m (x s) (v s) +
      (binding m (x t) 0 1 + binding m (x t) 0 2 + binding m (x t) 1 2)) / weight m :=
  harmonic H ho hc hs ht

theorem transport (H : Solves m I x v) {τ : ℝ → ℝ} {g : ℝ}
    (ht : τ s ∈ I) (clock : HasDerivAt τ g s) (i : Body) (k : Fin 3) :
    let b := fun z => scale m (v (τ z))
    let p := ∑ j, m j / 2 * (dot (accel m (x (τ s)) j) (v (τ s) j) +
      dot (v (τ s) j) (accel m (x (τ s)) j))
    let db := -(b s)^2 * g * p / weight m
    HasDerivAt b db s ∧
    HasDerivAt (fun z => b z * v (τ z) i k)
      (db * v (τ s) i k + b s * (accel m (x (τ s)) i k * g)) s :=
  pull H ht clock i k

theorem invariant {b K : ℝ → ℝ} {C p : ℝ} (nz : b s ≠ 0)
    (db : HasDerivAt b (-(b s)^2 * p / C) s) (dk : HasDerivAt K p s) :
    HasDerivAt (fun z => (b z)⁻¹ - K z / C) 0 s :=
  offset nz db dk

theorem regular {C r R b : ℝ} (hc : 0 < C) (hr : 0 < r) (hb : 0 < b)
    (rel : b⁻¹ = 1/(C*r) + R) : b/r = C/(1+C*r*R) :=
  local_rate hc hr hb rel

theorem third_edge {r h μ c : ℝ} (hr : 0 < r) (V U : V3)
    (en : h = dot V V/2 - μ/r) :
    r*(1 + dot (c • V - U) (c • V - U)) =
      r*(1 + dot U U) + 2*c^2*(μ+r*h) - 2*c*dot (r • V) U :=
  cross_rate hr V U en

theorem momentum {X Y P Q : ℝ → ℝ} {μ U V A B R D : ℝ}
    (dx : HasDerivAt X ((1+μ)*P s + μ*U) s)
    (dy : HasDerivAt Y ((1+μ)*Q s + μ*V) s)
    (dp : HasDerivAt P (-R*X s + μ*D*(A-X s)) s)
    (dq : HasDerivAt Q (-R*Y s + μ*D*(B-Y s)) s) :
    HasDerivAt (fun z => X z * Q z - Y z * P z)
      (μ*(U*Q s - V*P s + D*(X s*B-Y s*A))) s :=
  torque dx dy dp dq

theorem returns (I Y : ℕ → ℝ) (n : ℕ) {a b d : ℝ} (ha : 0 ≤ a)
    (energy : ∀ i < n, I (i+1) ≤ I i + d)
    (drift : ∀ i < n, Y (i+1) ≤ Y i + a*I i + b) :
    I n ≤ I 0 + n*d ∧
    Y n ≤ Y 0 + n*(a*I 0 + b) + n*((n:ℝ)-1)/2*a*d :=
  cycles I Y n ha energy drift

theorem width {n r : ℕ} (X : Fin n → Fin n → ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ)
    {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (gap : ((n:ℝ)+1)*(2*e) < a)
    (high : ∀ i, a ≤ |X i i|) (low : ∀ i j, i ≠ j → |X i j| ≤ e)
    (fit : ∀ i j, |(U*V) i j-X i j| ≤ e) : n ≤ r :=
  peaks X U V ha he gap high low fit

end Review.CommonClock
