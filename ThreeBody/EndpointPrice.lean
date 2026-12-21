module

public import ThreeBody.EndpointEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-214. One system of affine inequalities in the prefix prices,
two-end prices and answer. Only the proof forms sign predicates. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointPrice
open BlockArc BlockCheck BlockLearn EndpointDomain
open EndpointRelation (start)
open EndpointDiscovery.Equations (guard)

abbrev Prefix := ℕ → Z → ℝ
abbrev Pair := ℕ → Z → Z → ℝ

structure Rules (q : Query) (c : Data) (K : Z → Prop) (B : Prefix) (U : Pair)
    (τ δ : ℝ) : Prop where
  root : 1 + δ ≤ B (top c) (start q)
  rim : ∀ x, K x → (c.R:ℝ) ≤ ‖x‖ + 1 → B 0 x + δ ≤ 0
  cell : ∀ x y, K x → K y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → U 0 x y + δ ≤ 0
  left : ∀ j < top c, ∀ x, K x → B (j+1) x + δ ≤ B j x
  right : ∀ j < top c, ∀ x y, K x → K y →
    B (j+1) x + δ ≤ U j x y + B j y
  join : ∀ j < top c, ∀ x y z, K x → K y → K z →
    U (j+1) x z + δ ≤ U j x y + U j y z
  last : ∀ y, K y → ∀ i,
    |y (.inl i) - (c.answer i : ℝ)| + δ ≤ τ + U (top c) (start q) y

variable {q : Query} {c : Data} {K : Z → Prop} {B : Prefix} {U : Pair} {τ δ : ℝ}

/-- No flight, variation estimate, or time samples are assumed.
The set tested can strictly contain the smaller invariant set used here. -/
theorem sound {d b : ℕ} (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (small : Cell.Safe q.m (step q c) c.R)
    (init : valid (start q) ∧ ‖start q‖ ≤ (c.R:ℝ))
    (cover : ∀ x, valid x → ‖x‖ ≤ (c.R:ℝ) → guard q c d b x → K x)
    (a : Rules q c K B U (1/(10*2^q.p)) 0) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) := by
  let E := fun x => valid x ∧ ‖x‖ ≤ (c.R:ℝ) ∧ guard q c d b x
  have sub (x) (h : E x) := cover x h.1 h.2.1 h.2.2
  have pin : E (start q) :=
    ⟨init.1,init.2,EndpointDiscovery.Equations.launch q (step q c) d b⟩
  let D := fun j x => E x ∧ 0 < B j x
  let S := fun j x y => E y ∧ U j x y ≤ 0
  suffices Certified q c D S from this.sound
  refine ⟨⟨mass,apart,⟨pin,by linarith [a.root]⟩,small,?_,?_,?_,?_,?_⟩,fun _ h => h.1.1,?_⟩
  · intro x hx
    by_contra! h
    linarith [hx.2,a.rim x (sub x hx.1) h.le]
  · intro j hj x hx
    exact ⟨hx.1,by linarith [hx.2,a.left j hj x (sub x hx.1)]⟩
  · intro j hj x y hx hy
    exact ⟨hy.1,by linarith [hx.2,hy.2,a.right j hj x y (sub x hx.1) (sub y hy.1)]⟩
  · intro j hj x y z hx hy hz
    have join := a.join j hj x y z (sub x hx.1) (sub y hy.1) (sub z hz.1)
    exact ⟨hz.1,by linarith [hy.2,hz.2]⟩
  · intro y hy i
    linarith [hy.2,a.last y (sub y hy.1) i]
  · intro x y hx vy arc near
    have gy := EndpointDiscovery.Equations.propagate small.1 arc hx.1.2.2
    obtain ⟨w,_,endpt,dw⟩ := arc
    have ey : E y := ⟨vy,endpt ▸ (dw 1 ⟨zero_le_one,le_rfl⟩).1,gy⟩
    exact ⟨ey,by linarith [a.cell x y (sub x hx.1) (sub y ey) near]⟩

def reserve (δ : ℝ) (j : ℕ) := (2 * 2^j - 1) * δ

/-- Spending a little of the readout tolerance gives simultaneous
strict room, even if the original polynomials had tangencies. -/
theorem tighten (a : Rules q c K B U τ 0) (hδ : 0 ≤ δ)
    (room : 1 + 2 * 2^(top c) * δ ≤ B (top c) (start q)) :
    Rules q c K (fun j x => B j x - reserve δ j)
      (fun j x y => U j x y - reserve δ j)
      (τ + 2 * 2^(top c) * δ) δ := by
  have step' (j) : reserve δ (j+1) = 2 * reserve δ j + δ := by
    unfold reserve
    ring
  have base : reserve δ 0 = δ := by unfold reserve; ring
  have nn (j) : 0 ≤ reserve δ j := by
    induction j with
    | zero => rwa [base]
    | succ j ih => rw [step']; positivity
  constructor
  · unfold reserve; linarith
  · intro x hx h; linarith [a.rim x hx h,base]
  · intro x y hx hy h; linarith [a.cell x y hx hy h,base]
  · intro j hj x hx; linarith [a.left j hj x hx,step' j,nn j]
  · intro j hj x y hx hy; linarith [a.right j hj x y hx hy,step' j]
  · intro j hj x y z hx hy hz; linarith [a.join j hj x y z hx hy hz,step' j]
  · intro y hy i
    unfold reserve
    linarith [a.last y hy i]

/-- An even-only price at the second end cannot resolve this coordinate.
The mixed part must pay for the difference between the two branches. -/
theorem sign_cost {u w y a : ℝ} (link : u + w ≤ 0)
    (same : |y - a| ≤ τ + (u + w)) (flip : |-y - a| ≤ τ + (u - w)) :
    |y| ≤ τ - w := by
  rw [abs_le] at same flip ⊢
  constructor <;> linarith

/-- A second exact link from a nearby start forces variation in the
first argument of the top price. No perturbation of a cell is needed. -/
theorem separation {u v w y z a L ε : ℝ}
    (first : u ≤ 0) (other : v ≤ 0)
    (read : |y-a| ≤ τ+u) (test : |z-a| ≤ τ+w) (change : w-v ≤ L*ε) :
    |y-z| ≤ 2*τ + L*ε := by
  rw [abs_le] at read test ⊢
  constructor <;> linarith

/-- Price a composite squared residual, including a defect in the
proposed doubling identity. `b` is the first half's residual. -/
theorem square_join {a b e L z w₀ w₁ r₀ r₁ : ℝ}
    (nz : 0 ≤ z) (bound : z ≤ a + L*b + e) (weight : 0 ≤ w₁)
    (pay : 3*w₁ ≤ w₀) (gain : 3*w₁*L^2 ≤ w₀)
    (loss : 2*r₀ + 3*w₁*e^2 ≤ r₁) :
    w₁*z^2 - r₁ ≤ (w₀*b^2 - r₀) + (w₀*a^2 - r₀) := by
  have tri : z^2 ≤ 3*(a^2 + (L*b)^2 + e^2) := by
    nlinarith [sq_nonneg (a-L*b),sq_nonneg (a-e),sq_nonneg (L*b-e),
      mul_self_le_mul_self nz bound]
  linarith [mul_le_mul_of_nonneg_left tri weight,
    mul_le_mul_of_nonneg_right pay (sq_nonneg a),
    mul_le_mul_of_nonneg_right gain (sq_nonneg b)]

/-- A Lipschitz loss at the middle is paid by the first half's
quadratic price and a constant deducted from the prefix budget. -/
theorem square_right {u v L b w r s : ℝ} (pos : 0 < w)
    (pay : L^2 ≤ 4*w*s) (err : u ≤ v + L*b - r - s) :
    u ≤ (w*b^2 - r) + v := by
  have h : 0 ≤ w * (w*b^2 + s - L*b) := by
    linarith [sq_nonneg (2*w*b-L)]
  linarith [nonneg_of_mul_nonneg_right h pos]

end ThreeBody.EndpointPrice
