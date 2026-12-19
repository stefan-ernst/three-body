module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R25 / TB-141. The free-flight witness on the zero axial spin
section, and algebraic steps in the varying-axis argument. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ScalarJet

/- In either parity put t = s²/(1+h s²), g = 1/2-h. After removing
the common unit, the first four coefficients are those of
  p + q t + (r + u t) (1 + g t)^(5/2).
Use the same test on the even and odd numerator pairs. -/
def Rows (g p q r u : ℝ) : Prop :=
  p + r = 0 ∧ 2*q + 2*u + 5*g*r = 0 ∧
  15*g^2*r + 20*g*u = 0 ∧ 5*g^3*r + 30*g^2*u = 0

theorem parity {g p q r u : ℝ} (hg : g ≠ 0) (h : Rows g p q r u) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ u = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  have hr : r = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination (3*g/35)*c - (2/35)*d
  subst r
  have hu : u = 0 := by
    apply mul_left_cancel₀ hg
    linear_combination c/20
  exact ⟨by linarith, by linarith, rfl, hu⟩

/-- Each input is a coefficient of the cubic numerator, before
the parity change of variable and multiplication by the source weight. -/
def Pair (h m n p q r u : ℝ) : Prop :=
  Rows (1/2-h) (m*p) (m*(q-h*p)) (n*r) (n*(u-h*r))

theorem unpack {h m n p q r u : ℝ} (hh : 1/2 < h) (hm : 0 < m) (hn : 0 < n)
    (H : Pair h m n p q r u) : p = 0 ∧ q = 0 ∧ r = 0 ∧ u = 0 := by
  obtain ⟨a,b,c,d⟩ := parity (sub_ne_zero.mpr hh.ne) H
  simp only [mul_eq_zero, hm.ne', hn.ne', false_or] at a b c d
  subst p r
  simp_all

/-- Relative variations are (a,t,c), (d,e,f), (g,i,j), (k,l,o).
The last two hypotheses are the horizontal spin rows restricted
to the two surviving rotations. -/
theorem witness {b w h m n M N : ℝ}
    (hb : 0 < b) (hw : w = b+1) (hh : h = b^2+w^2)
    (hm : 0 < m) (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    {a t c d e f g i j k l o : ℝ}
    (even : Pair h M N (-3*a-c) (c-3*e) j (h*j-3*w*(b*g+w*j+l)))
    (odd : Pair h M N (2*f-3*(d+f+t)) f (o-3*w*i) (h*o-3*w*(b*k+w*o)))
    (position : m*c+n*j = 0) (velocity : m*f+n*o = 0)
    (spin : a = 0 → c = 0 → d = -t → e = 0 → f = 0 → i = 0 → j = 0 →
      k = 0 → l = -b*g → o = 0 → w*t+b*g = 0 ∧ b*t+w*g = 0) :
    a = 0 ∧ t = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧
    g = 0 ∧ i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ o = 0 := by
  have hw' : 0 < w := by linarith
  have h' : 1/2 < h := by nlinarith [sq_nonneg b]
  obtain ⟨ha,he,rfl,hl⟩ := unpack h' hM hN even
  obtain ⟨hd,rfl,hi,hk⟩ := unpack h' hM hN odd
  have hc : c = 0 := by simpa [hm.ne'] using position
  have ho : o = 0 := by simpa [hn.ne'] using velocity
  subst c o
  simp [hw'.ne', hb.ne'] at ha he hd hi hk hl
  have dl : l = -b*g := by linarith
  have dt : d = -t := by linarith
  obtain ⟨u,v⟩ := spin ha rfl dt he rfl hi rfl hk dl rfl
  have tg : t = g := by rw [hw] at u v; linarith
  have hg : g = 0 := by
    rw [tg, ← add_mul] at u
    exact (mul_eq_zero.mp u).resolve_left (by positivity)
  exact ⟨ha, tg.trans hg, rfl, by simp [dt,tg,hg], he, rfl, hg,
    hi, rfl, hk, by simp [dl,hg], rfl⟩

section Axis
variable {K : Type*} [Field K]
open scoped Matrix

/-- At a moving zero of the two incident lengths, the regular
position residues are proportional. Both velocities are orthogonal
to the common null direction, so even the mixed spin terms cannot
give nonisotropic angular momentum. -/
theorem nullSpin (a u v : Fin 3 → K) (A B C d : K)
    (aa : a ⬝ᵥ a = 0) (au : a ⬝ᵥ u = 0) (av : a ⬝ᵥ v = 0) :
    let J := A • (a ⨯₃ u) + B • ((d • a) ⨯₃ v) -
      C • (a ⨯₃ v + (d • a) ⨯₃ u)
    J ⬝ᵥ J = 0 := by
  have ua : u ⬝ᵥ a = 0 := (dotProduct_comm u a).trans au
  have va : v ⬝ᵥ a = 0 := (dotProduct_comm v a).trans av
  simp [map_smul, LinearMap.smul_apply, dotProduct_sub, sub_dotProduct, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, cross_dot_cross, aa, au, av, ua, va]

/-- Vary the six velocity coordinates freely with the two
configurations fixed. A candidate hidden edge `d` must be normal
to its residual spin for every such velocity. Opposite spin would
put both independent Jacobi columns on the same line. -/
theorem sign [CharZero K] {x r d : Fin 3 → K} {μ ν s : K}
    (m : μ ≠ 0) (l : ν ≠ 0) (hs : s = 1 ∨ s = -1)
    (nonparallel : (∃ u, d ⬝ᵥ (x ⨯₃ u) ≠ 0) ∨ (∃ v, d ⬝ᵥ (r ⨯₃ v) ≠ 0))
    (normal : ∀ u v, d ⬝ᵥ (s • (μ • (x ⨯₃ u) + ν • (r ⨯₃ v)) - μ • (x ⨯₃ u)) = 0) :
    s = 1 ∧ ∀ v, d ⬝ᵥ (r ⨯₃ v) = 0 := by
  have sn : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hr : ∀ v, d ⬝ᵥ (r ⨯₃ v) = 0 := fun v => by
    simpa [dotProduct_smul, sn, l] using normal 0 v
  obtain ⟨u, hu⟩ := nonparallel.resolve_right (by simp [hr])
  have h := normal u 0
  simp only [map_zero, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  rw [← sub_one_mul] at h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero m hu)), hr⟩

/-- A fixed symmetric quadratic form vanishing at a variable axis
is zero. Take two partial derivatives, including on the diagonal. -/
theorem axis [CharZero K] (D : Fin 3 → Derivation ℤ K K) (n : Fin 3 → K)
    (dn : ∀ i j, D i (n j) = if i = j then 1 else 0)
    (B : Fin 3 → Fin 3 → K) (symm : ∀ i j, B i j = B j i)
    (flat : ∀ i j l, D i (B j l) = 0)
    (eq : ∑ j, ∑ l, B j l * (n j * n l) = 0) : ∀ i j, B i j = 0 := by
  intro i j
  have h := congrArg (D i) eq
  simp only [map_sum, map_zero, Derivation.leibniz, flat, dn, smul_eq_mul, mul_zero,
    add_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  have s := congrArg (D j) h
  simp [map_sum, Derivation.leibniz, flat, dn, mul_ite, symm j i] at s
  exact s

/-- If `M = 1 + c wᵀ` has determinant one and `M Mᵀ = 1`, the
rank-one correction vanishes when `w` is nonisotropic. -/
theorem proper {c w : Fin 3 → K} (hw : w ⬝ᵥ w ≠ 0) (det : c ⬝ᵥ w = 0)
    (orth : ∀ i j, c i*w j + w i*c j + c i*c j*(w ⬝ᵥ w) = 0) :
    c = 0 := by
  funext i
  have h : ∑ j, (c i*w j + w i*c j + c i*c j*(w ⬝ᵥ w))*w j = 0 := by
    simp [orth]
  have eq : c i*(w ⬝ᵥ w)+w i*(c ⬝ᵥ w)+c i*(w ⬝ᵥ w)*(c ⬝ᵥ w) = 0 := by
    refine Eq.trans ?_ h
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  simpa [det, hw] using eq

end Axis
end ThreeBody.ScalarJet
