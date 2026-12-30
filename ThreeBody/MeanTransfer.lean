module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-246. Dyadic prices with elapsed time carried as a mean.
`X` can be the subtype satisfying every imposed germ equation. -/
@[expose] public noncomputable section
namespace ThreeBody.MeanTransfer
open Set Finset

def rate (t : ℕ → ℝ) (h : ℝ) (i j : ℕ) :=
  (t (i+2^j) - t i) / (2^j * h)

theorem split (t : ℕ → ℝ) {h : ℝ} (pos : 0 < h) (i j : ℕ) :
    rate t h i (j+1) = (rate t h i j + rate t h (i+2^j) j)/2 := by
  unfold rate
  rw [pow_succ, pow_succ, mul_two (2^j : ℕ), ← Nat.add_assoc]
  field_simp
  ring

def loss (e : ℝ) (δ : ℕ → ℝ) (j : ℕ) :=
  2^j * e + ∑ k ∈ range j, 2^(j-1-k) * δ k

theorem step (e : ℝ) (δ : ℕ → ℝ) (j : ℕ) :
    loss e δ (j+1) = 2 * loss e δ j + δ j := by
  unfold loss
  rw [sum_range_succ, mul_add, mul_sum]
  have eq : (∑ k ∈ range j, (2:ℝ)^(j+1-1-k) * δ k) =
      ∑ k ∈ range j, 2 * (2^(j-1-k) * δ k) := by
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show j+1-1-k = j-1-k+1 by omega, pow_succ]
    ring
  rw [eq, pow_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  ring

variable {X : Type*}

/-- A certificate bounds a real clock difference, even for signed
defects. The join tests every triple, reachable or not. -/
theorem telescope (x : ℕ → X) (t : ℕ → ℝ) {h : ℝ} (pos : 0 < h)
    (m : ℕ) (U : ℕ → X → X → ℝ → ℝ) (e : ℝ) (δ : ℕ → ℝ)
    (cell : ∀ i < 2^m, rate t h i 0 ∈ Icc (0:ℝ) 1 ∧
      U 0 (x i) (x (i+1)) (rate t h i 0) ≤ e)
    (join : ∀ j < m, ∀ u v w : X, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      U (j+1) u w ((a+b)/2) ≤ U j u v a + U j v w b + δ j)
    (j : ℕ) (le : j ≤ m) (i : ℕ) (endpt : i+2^j ≤ 2^m) :
    rate t h i j ∈ Icc (0:ℝ) 1 ∧ U j (x i) (x (i+2^j)) (rate t h i j) ≤ loss e δ j := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero] at endpt
    simpa [loss] using cell i endpt
  | succ j ih =>
    rw [pow_succ, mul_two, ← Nat.add_assoc] at endpt
    obtain ⟨a,ua⟩ := ih (by omega) i ((Nat.le_add_right _ _).trans endpt)
    obtain ⟨b,ub⟩ := ih (by omega) (i+2^j) endpt
    rw [split t pos, pow_succ, mul_two, ← Nat.add_assoc, step]
    exact ⟨⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩,
      (join j le _ (x (i+2^j)) _ _ a _ b).trans (by linarith)⟩

/-- A weak certificate has strict room simultaneously in all three
rows, using the same translation regardless of the readout functional. -/
theorem tighten (U : ℕ → X → X → ℝ → ℝ) (cell : X → X → ℝ → Prop)
    (m : ℕ) (s : X) (f : X → ℝ → ℝ) (η : ℝ)
    (base : ∀ x y a, cell x y a → U 0 x y a ≤ 0)
    (join : ∀ j < m, ∀ x y z : X, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      U (j+1) x z ((a+b)/2) ≤ U j x y a + U j y z b)
    (last : ∀ y, ∀ a ∈ Icc (0:ℝ) 1, f y a + 2*2^m*η ≤ U m s y a) :
    let V := fun j x y a => U j x y a - (2*2^j-1)*η
    (∀ x y a, cell x y a → V 0 x y a + η ≤ 0) ∧
    (∀ j < m, ∀ x y z : X, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      V (j+1) x z ((a+b)/2) + η ≤ V j x y a + V j y z b) ∧
    ∀ y, ∀ a ∈ Icc (0:ℝ) 1, f y a + η ≤ V m s y a := by
  dsimp only
  refine ⟨fun x y a h => ?_,fun j hj x y z a ha b hb => ?_,fun y a ha => ?_⟩
  · rw [pow_zero]
    linarith [base x y a h]
  · rw [pow_succ]
    linarith [join j hj x y z a ha b hb]
  · linarith [last y a ha]

/-- Halving need not decide a zero midpoint comparison. -/
theorem child {l w s : ℝ} (lo : l+w/4 ≤ s) (hi : s ≤ l+3*w/4) :
    ∃ i : ℕ, i ≤ 2 ∧ l+i*w/4+(w/2)/4 ≤ s ∧ s ≤ l+i*w/4+3*(w/2)/4 := by
  by_cases a : s ≤ l+3*w/8
  · exact ⟨0,by decide,by push_cast; linarith,by push_cast; linarith⟩
  by_cases b : s ≤ l+5*w/8
  · exact ⟨1,by decide,by push_cast; linarith,by push_cast; linarith⟩
  exact ⟨2,by decide,by push_cast; linarith,by push_cast; linarith⟩

/-- Two live indices on the half-width mesh differ by at most one. -/
theorem frontier {i j : ℕ} {w s : ℝ} (pos : 0 < w)
    (lo : j*w/2 < s) (hi : s < i*w/2+w) : j ≤ i+1 := by
  by_contra! h
  have q : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right q pos.le]

/-- Three possibly different top prices. Only two signs and one
state component are priced, never the competitor's inverse clock. -/
theorem trap {l r s τ M x ans : ℝ} (t : ℝ → ℝ)
    (mono : Monotone t) (target : t s = 1) (speed : 0 ≤ M)
    {u v w : ℝ} (left : t l - 1 + τ ≤ u) (right : 1 - t r + τ ≤ v)
    (read : |x-ans| ≤ τ+w) (hu : u < τ) (hv : v < τ) (hw : w < τ)
    {z : ℝ} (move : l ≤ s → s ≤ r → |z-x| ≤ M*(s-l)) :
    l < s ∧ s < r ∧ |z-ans| ≤ M*(r-l) + 2*τ := by
  have a : l < s := lt_of_not_ge fun h => by linarith [mono h]
  have b : s < r := lt_of_not_ge fun h => by linarith [mono h]
  refine ⟨a,b,?_⟩
  have shift := move a.le b.le
  rw [abs_le] at read shift ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left b.le speed]

/-- Eliminate all future grid membership assumptions at once. `deg d`
means degree at most d. The finite order bound is needed at the
competitor, not just at the rational launch. -/
theorem propagate (flow : X → ℝ → X) (deg : ℕ → (X → ℝ) → Prop)
    (jet : ℕ → (X → ℝ) → X → ℝ) (s r : X) (D B N : ℕ)
    (growth : ∀ f, deg D f → ∀ i ≤ N, deg B (jet i f))
    (along : ∀ f, (∀ t, f (flow s t) = 0) →
      ∀ i ≤ N, ∀ t, jet i f (flow s t) = 0)
    (finite : ∀ f, deg D f → (∀ i ≤ N, jet i f r = 0) →
      ∀ t, f (flow r t) = 0)
    (atStart : ∀ g, deg B g → (∀ t, g (flow s t) = 0) → g r = 0) :
    ∀ t f, deg D f → (∀ u, f (flow s u) = 0) → f (flow r t) = 0 := by
  intro t f df id
  exact finite f df (fun i hi => atStart _ (growth f df i hi) (along f id i hi)) t

end ThreeBody.MeanTransfer
