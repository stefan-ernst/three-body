import ThreeBody.ScalarJet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- R25. Read the two numerator cubics from the variations of
the physical edge vectors. The free limit, convergence, invariant
section and generic field arguments remain paper inputs. -/
noncomputable section
namespace Review.ScalarJet
open ThreeBody.ScalarJet
open scoped Matrix

abbrev V := Fin 3 → ℝ

def cubic (r u x v : V) : Fin 4 → ℝ :=
  let p := r ⬝ᵥ x
  let q := r ⬝ᵥ v + u ⬝ᵥ x
  let t := u ⬝ᵥ v
  ![(r ⬝ᵥ r)*x 2 - 3*r 2*p,
    (r ⬝ᵥ r)*v 2 + 2*(r ⬝ᵥ u)*x 2 - 3*(r 2*q + u 2*p),
    (u ⬝ᵥ u)*x 2 + 2*(r ⬝ᵥ u)*v 2 - 3*(r 2*t + u 2*q),
    (u ⬝ᵥ u)*v 2 - 3*u 2*t]

def test (h m n p q r s : ℝ) :=
  let g := 1/2-h
  let z := n*(s-h*r)
  m*p+n*r = 0 ∧ 2*(m*(q-h*p))+2*z+5*g*(n*r) = 0 ∧
    15*g^2*(n*r)+20*g*z = 0 ∧ 5*g^3*(n*r)+30*g^2*z = 0

set_option maxHeartbeats 800000 in
theorem rank (m n M N b B C : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hb : 0 < b) (hB : 0 < B) (hC : 0 < C)
    (x v z u : V) :
    let w := b+1
    let r₁ : V := ![1,0,1]
    let u₁ : V := ![0,1,0]
    let r₂ : V := ![0,1,0]
    let u₂ : V := ![b,0,w]
    let p := cubic r₁ u₁ x v
    let q := cubic r₂ u₂ z u
    let h := b^2+w^2
    let dJ := (b*B) • (x ⨯₃ u₁ + r₁ ⨯₃ v) + B • (z ⨯₃ u₂ + r₂ ⨯₃ u) -
      C • (x ⨯₃ u₂ + r₁ ⨯₃ u + z ⨯₃ u₁ + r₂ ⨯₃ v)
    test h M N (p 0) (p 2) (q 0) (q 2) →
    test h M N (p 1) (p 3) (q 1) (q 3) →
    m*x 2+n*z 2 = 0 → m*v 2+n*u 2 = 0 → dJ 0 = 0 → dJ 1 = 0 →
    x = 0 ∧ v = 0 ∧ z = 0 ∧ u = 0 := by
  intro w r₁ u₁ r₂ u₂ p q h dJ even odd pos vel s t
  have he : Pair h M N (-3*x 0-x 2) (x 2-3*v 1) (z 2)
      (h*z 2-3*w*(b*z 0+w*z 2+u 1)) := by
    change Pair h M N (p 0) (p 2) (q 0) (q 2) at even
    convert even using 1 <;>
      simp [p,q,cubic,r₁,u₁,r₂,u₂,dotProduct,Fin.sum_univ_three,h] <;> ring
  have ho : Pair h M N (2*v 2-3*(v 0+v 2+x 1)) (v 2) (u 2-3*w*z 1)
      (h*u 2-3*w*(b*u 0+w*u 2)) := by
    change Pair h M N (p 1) (p 3) (q 1) (q 3) at odd
    convert odd using 1 <;>
      simp [p,q,cubic,r₁,u₁,r₂,u₂,dotProduct,Fin.sum_univ_three,h] <;> ring_nf <;> simp
  have R := witness hb (show w = b+1 from rfl) rfl hm hn hM hN he ho pos vel
  have zero := R (by
    intro a c d e f i j k l o
    simp [dJ,r₁,r₂,u₁,u₂,cross_apply,a,c,d,e,f,i,j,k,l,o] at s t
    constructor
    · rw [mul_comm w]
      exact s.resolve_left hC.ne'
    · apply mul_left_cancel₀ hB.ne'
      linear_combination -t)
  obtain ⟨a,y,c,d,e,f,g,i,j,k,l,o⟩ := zero
  refine ⟨?_,?_,?_,?_⟩ <;> funext r <;> fin_cases r <;>
    simp [a,y,c,d,e,f,g,i,j,k,l,o]

variable {K : Type*} [Field K] [CharZero K]

theorem orientation (D : Fin 3 → Derivation ℤ K K) (n c w : Fin 3 → K)
    (dn : ∀ i j, D i (n j) = if i = j then 1 else 0)
    (hw : w ⬝ᵥ w ≠ 0) (det : c ⬝ᵥ w = 0) :
    let B := fun i j => c i*w j + w i*c j + c i*c j*(w ⬝ᵥ w)
    (∀ i j l, D i (B j l) = 0) →
    (∑ j, ∑ l, B j l * (n j*n l)) = 0 → c = 0 := by
  intro B flat eq
  exact proper hw det (axis D n dn B (by intros; unfold B; ring) flat eq)

theorem spinSign {x r d : Fin 3 → K} {μ ν s : K} (m : μ ≠ 0) (l : ν ≠ 0)
    (hs : s = 1 ∨ s = -1)
    (ind : (∃ u, d ⬝ᵥ (x ⨯₃ u) ≠ 0) ∨ (∃ v, d ⬝ᵥ (r ⨯₃ v) ≠ 0))
    (perp : ∀ u v, d ⬝ᵥ (s • (μ • (x ⨯₃ u) + ν • (r ⨯₃ v)) - μ • (x ⨯₃ u)) = 0) :
    s = 1 ∧ ∀ v, d ⬝ᵥ (r ⨯₃ v) = 0 :=
  ThreeBody.ScalarJet.sign m l hs ind perp

end Review.ScalarJet
