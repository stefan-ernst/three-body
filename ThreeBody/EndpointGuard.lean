module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-107. The endpoint relation carries a scalar budget independently
of the accuracy of its state fit. No normal response is interpolated. -/
@[expose] public section
namespace ThreeBody.EndpointGuard
open Set

/-- The loss factor `1/(1-d)` has short rational descriptions after
doubling, even when `1/d` is exponential in the input length. -/
theorem budget {d x y : ℝ} (hd : 0 ≤ d) (small : 2*d ≤ 1)
    (start : x ≤ 1-2*d) (left : (1-d)*y ≤ x) :
    x ≤ 1-d ∧ y ≤ 1-d ∧
    (∀ z : ℝ, 0 ≤ z → (1-d)*z ≤ y → (1-2*d)*z ≤ x) := by
  refine ⟨by linarith,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
    nlinarith [sq_nonneg d]
  intro z hz right
  linarith [mul_le_mul_of_nonneg_left right (show 0 ≤ 1-d by linarith),
    mul_nonneg (sq_nonneg d) hz]

/-- Turning a quadratic energy into a strict linear cut: `e` is
the energy at the start, `a` absorbs the cubic and jet errors.
Both fitted ordinates include the same positive floor. -/
theorem floor {d e a x y : ℝ} (hd : 0 < d) (small : d ≤ 1)
    (he : 0 ≤ e) (ha : a ≤ d/64)
    (start : e + 1/8 - a ≤ x)
    (stop : y ≤ (1+d/4)*e + 1/8 + 2*a) :
    (1-d)*y + d/16 ≤ x := by
  linarith [mul_le_mul_of_nonneg_left stop (show 0 ≤ 1-d by linarith),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-d by linarith),
    mul_nonneg hd.le he, mul_nonneg (sq_nonneg d) he, sq_nonneg d]

section State
variable {X : Type*} [PseudoMetricSpace X] {L r ε : ℝ}

/-- The fitted left endpoint `p` is put back near the carrier at
`s` before the right fit is used. `w` is its carrier representative. -/
theorem snap {p u s w v : X} {A : X → X} (hl : 1 ≤ L)
    (left : dist p u ≤ ε) (near : dist s p ≤ 2*ε)
    (tube : dist w s ≤ ε) (right : dist v (A w) ≤ ε)
    (gain : dist (A w) (A u) ≤ L * dist w u) :
    dist v (A u) ≤ (1+4*L)*ε := by
  have d : dist w u ≤ 4*ε := by
    linarith [dist_triangle w s u, dist_triangle s p u]
  linarith [dist_triangle v (A w) (A u),
    mul_le_mul_of_nonneg_left d (zero_le_one.trans hl)]

/-- `u` is the image of a representative of the first start; `w`
represents the admitted middle. Only this pair on the carrier needs
a gain. The second endpoint need not be close to a specified fibre
of the derivative in a normal direction. -/
theorem double {p q y z u w out : X} {A : X → X}
    (hl : 1 ≤ L) (hr : 0 ≤ r) (small : 4*ε ≤ r)
    (first : dist p u ≤ ε) (second : dist q (A w) ≤ ε)
    (top : dist out (A u) ≤ ε) (tube : dist w y ≤ ε)
    (left : dist y p ≤ r) (right : dist z q ≤ r)
    (gain : dist (A w) (A u) ≤ L * dist w u) :
    dist z out ≤ 2*(L+1)*r := by
  have d : dist w u ≤ 2*r := by
    linarith [dist_triangle w y u, dist_triangle y p u]
  rw [dist_comm out] at top
  linarith [dist_triangle z q out, dist_triangle q (A w) out,
    dist_triangle (A w) (A u) out,
    mul_le_mul_of_nonneg_left d (zero_le_one.trans hl)]

def domain (U : Set X) (Q : X → ℝ) (d : ℝ) (x : X) :=
  x ∈ U ∧ Q x ≤ 1-d

def link (U : Set X) (Q : X → ℝ) (d r : ℝ) (P : X → Set X) (x y : X) :=
  y ∈ U ∧ (1-d)*Q y ≤ Q x ∧ ∃ p ∈ P x, dist y p ≤ r

/-- Closure of both tests under composition, including every choice
of patch at a seam. `rep` and `A` occur only in the hypotheses. -/
theorem compose {U : Set X} {Q : X → ℝ} {P R : X → Set X} {d : ℝ}
    (rep A : X → X) (pos : ∀ x ∈ U, 0 ≤ Q x)
    (hd : 0 ≤ d) (small : 2*d ≤ 1) (hl : 1 ≤ L) (hr : 0 ≤ r) (fine : 4*ε ≤ r)
    (tube : ∀ x ∈ U, dist (rep x) x ≤ ε)
    (fit : ∀ x ∈ U, ∀ p ∈ P x, dist p (A (rep x)) ≤ ε)
    (cover : ∀ x ∈ U, ∃ p ∈ R x, dist p (A (A (rep x))) ≤ ε)
    (gain : ∀ x ∈ U, ∀ y ∈ U,
      dist (A (rep y)) (A (A (rep x))) ≤ L * dist (rep y) (A (rep x)))
    {x y : X} (start : domain U Q (2*d) x) (left : link U Q d r P x y) :
    domain U Q d x ∧ domain U Q d y ∧
    ∀ z, link U Q d r P y z → link U Q (2*d) (2*(L+1)*r) R x z := by
  obtain ⟨hx,dx⟩ := start
  obtain ⟨hy,dy,p,hp,py⟩ := left
  obtain ⟨sx,sy,pay⟩ := budget hd small dx dy
  refine ⟨⟨hx,sx⟩,⟨hy,sy⟩,?_⟩
  rintro z ⟨hz,dz,q,hq,qz⟩
  obtain ⟨out,ho,err⟩ := cover x hx
  exact ⟨hz,pay _ (pos z hz) dz,out,ho,
    double hl hr fine (fit x hx p hp) (fit y hy q hq) err (tube y hy) py qz (gain x hx y hy)⟩

end State

/-- A fit resolving displacements of size `h` more accurately than
`h` yields a fit of the response, regardless of coefficient size. -/
theorem quotient {a b u v h j δ ε : ℝ} (hh : 0 < h)
    (base : |a-u| ≤ ε*h) (tip : |b-v| ≤ ε*h)
    (linear : |v-u-h*j| ≤ δ*h) :
    |(b-a)/h-j| ≤ 2*ε+δ := by
  rw [div_sub' hh.ne',abs_div,abs_of_pos hh]
  apply (div_le_iff₀ hh).mpr
  obtain ⟨_,_⟩ := abs_le.mp base
  obtain ⟨_,_⟩ := abs_le.mp tip
  obtain ⟨_,_⟩ := abs_le.mp linear
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Each disjoint sign change costs a distinct real root. -/
theorem oscillations (p : Polynomial ℝ) {n : ℕ} (a b : Fin n → ℝ)
    (order : ∀ i, a i < b i) (sep : ∀ i j, i < j → b i ≤ a j)
    (sign : ∀ i, p.eval (a i) * p.eval (b i) < 0) : n ≤ p.natDegree := by
  classical
  by_cases hp : p = 0
  · by_cases hn : n = 0
    · simp [hn]
    simpa [hp] using sign ⟨0,Nat.pos_of_ne_zero hn⟩
  have root (i : Fin n) : ∃ x ∈ Ioo (a i) (b i), p.eval x = 0 := by
    rcases mul_neg_iff.mp (sign i) with h|h
    · exact intermediate_value_Ioo' (order i).le p.continuous.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo (order i).le p.continuous.continuousOn h
  choose x inside zero using root
  have inc : StrictMono x := by
    intro i j hij
    exact (inside i).2.trans_le ((sep i j hij).trans (inside j).1.le)
  let Z := Finset.univ.image x
  have sub : Z.val ⊆ p.roots := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show y ∈ Z from hy)
    exact (Polynomial.mem_roots hp).mpr (zero i)
  simpa [Z,Finset.card_image_of_injective _ inc.injective] using
    Polynomial.card_le_degree_of_subset_roots sub

end ThreeBody.EndpointGuard
