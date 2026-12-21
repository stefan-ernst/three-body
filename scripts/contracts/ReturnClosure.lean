import ThreeBody.ReturnClosure
import Mathlib.Tactic.Linarith

namespace Review.ReturnClosure
open ThreeBody Set Filter Topology

-- No surjectivity onto a full phase circle and no periodic angle.
theorem phases {S G : Type*} [TopologicalSpace S] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    {Z : Set (S × G)} (closed : IsClosed Z) {x y : S} (base : (x,(0:G)) ∈ Z)
    {p q r : ℕ → S} {u v w : ℕ → G} {g h e : G}
    (px : Tendsto p atTop (𝓝 x)) (qx : Tendsto q atTop (𝓝 x))
    (ry : Tendsto r atTop (𝓝 y)) (ug : Tendsto u atTop (𝓝 g))
    (vg : Tendsto v atTop (𝓝 (g+e))) (wh : Tendsto w atTop (𝓝 h))
    (back₁ : ∀ a, (x,a) ∈ Z → ∀ i, (p i,a+u i) ∈ Z)
    (back₂ : ∀ a, (y,a) ∈ Z → ∀ i, (q i,a+v i) ∈ Z)
    (forward : ∀ a, (x,a) ∈ Z → ∀ i, (r i,a+w i) ∈ Z) :
    (y,-e) ∈ Z :=
  ThreeBody.ReturnClosure.lift closed base px qx ry ug vg wh back₁ back₂ forward

theorem finite_window (d : ℕ → ℤ → ℝ) (n r : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (initial : ∀ i : ℤ, |i| ≤ (n:ℤ)*r → d 0 i ≤ 1)
    (localStep : ∀ k < n, ∀ i : ℤ, |i| ≤ ((n:ℤ)-k-1)*r →
      ∀ b : ℝ, (∀ j : ℤ, |j-i| ≤ r → d k j ≤ b) → d (k+1) i ≤ b/2+ε) :
    d n 0 ≤ 1 / 2^n + 2*ε :=
  ThreeBody.ReturnClosure.cone d r n he initial localStep

-- The decision uses a provisional clock. The two different actual
-- clocks need not be computable at decision time.
theorem common_date (s e : ℕ → ℝ) (T A C U : ℝ) (u : Bool → ℕ → ℝ)
    (estimate : ∀ i, |e i - s i| ≤ 1)
    (duration : ∀ i, s (i+1) ≤ s i + U)
    (early : e 0 < T - (A+C+U+3))
    (late : ∃ i, T - (A+C+U+3) ≤ e i)
    (tail : ∀ b j, |u b j - s j| ≤ C) :
    ∃ j, (∀ i < j, e i < T - (A+C+U+3)) ∧ T - (A+C+U+3) ≤ e j ∧
      ∀ b, A < T-u b j ∧ T-u b j < A+2*C+U+5 := by
  obtain ⟨j,h,k,w⟩ := ThreeBody.ReturnClosure.calendar s e T A C U estimate duration early late
  exact ⟨j,h,k,fun b => w _ (tail b j)⟩

theorem clocks (n : ℕ) (s t d : ℕ → ℝ) (a δ : ℝ)
    (early : |s 0 - t 0| ≤ a)
    (box : ∀ j ≤ n, |s j - t j| ≤ 2*a → d j < δ →
      |s j - t j| ≤ a ∧ (j < n → |(s (j+1)-s j) - (t (j+1)-t j)| ≤ a))
    (late : |s n - t n| ≤ 2*a → δ ≤ d n) : ∃ j ≤ n, δ ≤ d j := by
  apply ThreeBody.ReturnClosure.clock (fun i => s i - t i) d early _ late
  intro j hj close small
  obtain ⟨l,r⟩ := box j hj close small
  exact ⟨l,fun h => by rw [show s (j+1)-t (j+1)-(s j-t j) =
    s (j+1)-s j-(t (j+1)-t j) by ring]; exact r h⟩

-- Both chains need only be in the closed test set. No lower bound
-- on a prefix price at the alternative launch is available.
theorem two_costs {X : Type*} (m : ℕ) (K : X → Prop) (U : ℕ → X → X → ℝ)
    (x y : ℕ → X) (f : X → ℝ) (a τ L ε : ℝ)
    (join : ∀ j < m, ∀ r s t, K r → K s → K t → U (j+1) r t ≤ U j r s + U j s t)
    (hx : ∀ i ≤ 2^m, K (x i)) (hy : ∀ i ≤ 2^m, K (y i))
    (cx : ∀ i < 2^m, U 0 (x i) (x (i+1)) ≤ 0)
    (cy : ∀ i < 2^m, U 0 (y i) (y (i+1)) ≤ 0)
    (read : ∀ z, K z → |f z-a| ≤ τ + U m (x 0) z)
    (change : U m (x 0) (y (2^m)) - U m (y 0) (y (2^m)) ≤ L*ε)
    (gap : 3*τ < |f (x (2^m)) - f (y (2^m))|) (ht : 0 < τ) :
    τ < L*ε ∧ 0 < U 0 (x 0) (y 1) := by
  constructor
  · linarith [ThreeBody.ReturnClosure.cost join x y hx hy cx cy f read change]
  · by_contra! h
    linarith [ThreeBody.ReturnClosure.swap join x y hx hy cx cy f read h]

end Review.ReturnClosure
