module
public import ThreeBody.PairClock
public import ThreeBody.ShiftWidth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-235. The kinetic clock is a polynomial on a fit and a shifted
harmonic combination of all three lengths on Newtonian motion. -/
@[expose] public noncomputable section
namespace ThreeBody.CommonClock

def weight (m : Body → ℝ) := m 0*m 1 + m 0*m 2 + m 1*m 2
def kin (m : Body → ℝ) (v : Triple) := ∑ i, (m i / 2) * dot (v i) (v i)
def scale (m : Body → ℝ) (v : Triple) := (1/2 + kin m v / weight m)⁻¹
def rate (m : Body → ℝ) (b : ℝ) (w : Triple) := b^2/2 + kin m w / weight m

variable {m : Body → ℝ}

theorem wt (h : ∀ i, 0 < m i) : 0 < weight m := by
  have := h 0
  have := h 1
  have := h 2
  unfold weight
  positivity

theorem kn (h : ∀ i, 0 < m i) (v : Triple) : 0 ≤ kin m v :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (by have := h i; positivity) (dot_nonneg _)

theorem floor (h : ∀ i, 0 < m i) (b : ℝ) (w : Triple) :
    b^2/2 ≤ rate m b w :=
  le_add_of_nonneg_right (div_nonneg (kn h w) (wt h).le)

theorem positive (h : ∀ i, 0 < m i) (v : Triple) : 0 < scale m v := by
  have := div_nonneg (kn h v) (wt h).le
  unfold scale
  positivity

theorem on_graph (h : ∀ i, 0 < m i) (v : Triple) :
    let b := scale m v
    rate m b (PairClock.scaled b v) = b := by
  have k (b : ℝ) : kin m (PairClock.scaled b v) = b^2 * kin m v := by
    unfold kin
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [dot, PairClock.scaled, Fin.sum_univ_three]
    ring
  have nz : 0 < 1/2 + kin m v / weight m :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (kn h v) (wt h).le)
  dsimp only [rate]
  rw [k, show ∀ b : ℝ, b^2/2 + b^2 * kin m v / weight m =
    b^2 * (1/2 + kin m v / weight m) from fun b => by ring]
  unfold scale
  rw [sq, mul_assoc, inv_mul_cancel₀ nz.ne', mul_one]

variable {I : Set ℝ} {x v : Path 3} {s t : ℝ}

theorem harmonic (H : Solves m I x v) (ho : IsOpen I) (hc : IsPreconnected I)
    (hs : s ∈ I) (ht : t ∈ I) :
    (scale m (v t))⁻¹ = 1/2 + (energy m (x s) (v s) +
      (binding m (x t) 0 1 + binding m (x t) 0 2 + binding m (x t) 1 2)) / weight m := by
  rw [(H.conserved ho hc hs ht).2.2, energy, sub_add_cancel, scale, inv_inv]
  rfl

def power (m : Body → ℝ) (x v : Triple) :=
  ∑ i, (m i / 2) * (dot (accel m x i) (v i) + dot (v i) (accel m x i))

theorem pull (H : Solves m I x v) {τ : ℝ → ℝ} {g : ℝ}
    (ht : τ s ∈ I) (clock : HasDerivAt τ g s) (i : Body) (k : Fin 3) :
    let b := fun z => scale m (v (τ z))
    let p := power m (x (τ s)) (v (τ s))
    let db := -(b s)^2 * g * p / weight m
    HasDerivAt b db s ∧
    HasDerivAt (fun z => b z * v (τ z) i k)
      (db * v (τ s) i k + b s * (accel m (x (τ s)) i k * g)) s := by
  have dk : HasDerivAt (fun z => kin m (v z)) (power m (x (τ s)) (v (τ s))) (τ s) :=
    HasDerivAt.fun_sum (A := fun i z => m i/2 * dot (v z i) (v z i))
      fun i _ => (dot_deriv (p := fun z => v z i) (q := fun z => v z i)
        (H.gravity _ ht i) (H.gravity _ ht i)).const_mul (m i / 2)
  have nz : 0 < 1/2 + kin m (v (τ s)) / weight m :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (kn H.positive _) (wt H.positive).le)
  dsimp only
  suffices db : HasDerivAt (fun z => scale m (v (τ z)))
      (-(scale m (v (τ s)))^2 * g * power m (x (τ s)) (v (τ s)) / weight m) s from
    ⟨db, db.fun_mul ((H.gravity _ ht i k).comp s clock)⟩
  · apply (((dk.comp s clock).div_const (weight m) |>.const_add (1/2)).fun_inv nz.ne').congr_deriv
    simp only [Function.comp_apply, scale, inv_pow]
    ring

/-- The residual lift has a constant inverse-speed offset off the graph. -/
theorem offset {b K : ℝ → ℝ} {C p : ℝ} (nz : b s ≠ 0)
    (db : HasDerivAt b (-(b s)^2 * p / C) s) (dk : HasDerivAt K p s) :
    HasDerivAt (fun z => (b z)⁻¹ - K z / C) 0 s := by
  apply ((db.fun_inv nz).fun_sub (dk.div_const C)).congr_deriv
  rw [neg_mul, neg_div C (b s^2 * p), neg_neg, div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero 2 nz),
    sub_self]

/-- Near either star passage write `1/b=1/(C r)+R`. The multiplier
of the regular Sundman field has a nonsingular expression at r=0. -/
theorem local_rate {C r R b : ℝ} (hc : 0 < C) (hr : 0 < r) (hb : 0 < b)
    (rel : b⁻¹ = 1/(C*r) + R) : b/r = C/(1+C*r*R) := by
  have e : 1+C*r*R = C*r*b⁻¹ := by rw [rel]; field_simp
  rw [e]
  field_simp

/-- Cancellation in the other clock: `V` is the fast relative
velocity, `U` is slow, `c V − U` is the planet difference. -/
theorem cross_rate {r h μ c : ℝ} (hr : 0 < r) (V U : V3)
    (en : h = dot V V/2 - μ/r) :
    r*(1 + dot (c • V - U) (c • V - U)) =
      r*(1 + dot U U) + 2*c^2*(μ+r*h) - 2*c*dot (r • V) U := by
  rw [en]
  simp [dot, Fin.sum_univ_three]
  field_simp
  ring

/-- One oriented component of heliocentric position crossed with
barycentric planet velocity. Both the indirect and direct terms remain. -/
theorem torque {X Y P Q : ℝ → ℝ} {μ U V A B R D : ℝ}
    (dx : HasDerivAt X ((1+μ)*P s + μ*U) s)
    (dy : HasDerivAt Y ((1+μ)*Q s + μ*V) s)
    (dp : HasDerivAt P (-R*X s + μ*D*(A-X s)) s)
    (dq : HasDerivAt Q (-R*Y s + μ*D*(B-Y s)) s) :
    HasDerivAt (fun z => X z * Q z - Y z * P z)
      (μ*(U*Q s - V*P s + D*(X s*B-Y s*A))) s := by
  apply ((dx.fun_mul dq).fun_sub (dy.fun_mul dp)).congr_deriv
  ring

/-- The triangular cycle estimate. At `n` returns the energy leakage
costs at most a quadratic term in the slower coordinates, even when
the individual increments have no cancellation. -/
theorem cycles (I Y : ℕ → ℝ) (n : ℕ) {a b d : ℝ} (ha : 0 ≤ a)
    (energy : ∀ i < n, I (i+1) ≤ I i + d)
    (drift : ∀ i < n, Y (i+1) ≤ Y i + a*I i + b) :
    I n ≤ I 0 + n*d ∧
    Y n ≤ Y 0 + n*(a*I 0 + b) + n*((n:ℝ)-1)/2*a*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ei, yi⟩ := ih (fun i h => energy i (by omega)) (fun i h => drift i (by omega))
    push_cast
    constructor
    · linarith [energy n (by omega)]
    · linarith [drift n (by omega), mul_le_mul_of_nonneg_left ei ha]

/-- The different passages need neither equal height nor equal sign. -/
theorem peaks {n r : ℕ} (X : Fin n → Fin n → ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ)
    {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (gap : ((n:ℝ)+1)*(2*e) < a)
    (high : ∀ i, a ≤ |X i i|) (low : ∀ i j, i ≠ j → |X i j| ≤ e)
    (fit : ∀ i j, |(U*V) i j-X i j| ≤ e) : n ≤ r := by
  let W := Matrix.of fun i k => (X i i)⁻¹ * U i k
  apply ShiftWidth.wide W V (A := 1/2) (ε := 2*e/a) (by positivity)
  · rw [← mul_div_assoc, ← add_div, div_lt_iff₀ ha]
    linarith
  intro i j
  have pos := ha.trans_le (high i)
  have eq : (W*V) i j = (U*V) i j / X i i := by
    rw [div_eq_inv_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    simp only [W, Matrix.of_apply, mul_assoc]
  rw [eq, show (if i = j then 2*(1/2:ℝ) else 0) =
      (if i = j then X i i else 0) / X i i by
        split
        · rw [div_self (abs_pos.mp pos)]; norm_num
        · rw [zero_div], ← sub_div, abs_div]
  refine div_le_div₀ (by positivity) ?_ ha (high i)
  apply le_trans (abs_sub_le _ (X i j) _)
  rw [two_mul]
  refine add_le_add (fit i j) ?_
  split
  · subst j; simpa using he
  · simpa using low i j (by assumption)

end ThreeBody.CommonClock
