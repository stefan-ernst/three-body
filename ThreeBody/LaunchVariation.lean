module

public import ThreeBody.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-55. Endpoint transport of the canonical one-form on an ordinary
Newtonian arc. Coordinates are positions and velocities, so the pairing
includes the masses. The variations solve the explicit linearized equations;
no inverse of a position projection or nonzero spin is assumed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.LaunchVariation
variable {m : Body → ℝ} {I : Set ℝ} {x v u w y z : Path 3} {s t : ℝ}

def pair (m : Body → ℝ) (p q : Triple) := ∑ i, m i * dot (p i) (q i)

def linear (m : Body → ℝ) (p u : Triple) : Triple := fun i k =>
  ∑ j, if i = j then 0 else
    m j * ((u j k-u i k) / separation (p i) (p j)^3 -
      3*(p j k-p i k)*radial p u i j / separation (p i) (p j)^5)

structure Tangent (m : Body → ℝ) (I : Set ℝ) (x u w : Path 3) : Prop where
  position : ∀ t ∈ I, ∀ i k, HasDerivAt (fun r => u r i k) (w t i k) t
  velocity : ∀ t ∈ I, ∀ i k, HasDerivAt (fun r => w r i k) (linear m (x t) (u t) i k) t

lemma pair_comm (m : Body → ℝ) (a b : Triple) : pair m a b = pair m b a := by
  unfold pair dot
  exact Finset.sum_congr rfl fun i _ => congrArg (m i * ·)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private lemma rate {a b : Triple}
    (ha : ∀ i k, HasDerivAt (fun r => u r i k) (a i k) t)
    (hb : ∀ i k, HasDerivAt (fun r => y r i k) (b i k) t) :
    HasDerivAt (fun r => pair m (u r) (y r)) (pair m a (y t) + pair m (u t) b) t := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum (A:=fun i r => m i * dot (u r i) (y r i))
  intro i _
  rw [← mul_add]
  exact (dot_deriv (p:=fun r => u r i) (q:=fun r => y r i) (ha i) (hb i)).const_mul _

/-- Pair the two directed contributions for each unordered interaction. -/
theorem symmetric (m : Body → ℝ) (p a b : Triple) :
    pair m a (linear m p b) = pair m b (linear m p a) := by
  let term := fun (a b : Triple) (i j : Body) =>
    if i = j then (0:ℝ) else
    ∑ k, m i * (a i k * (m j * ((b j k-b i k) / separation (p i) (p j)^3 -
      3*(p j k-p i k)*radial p b i j / separation (p i) (p j)^5)))
  have swap (a b : Triple) : pair m a (linear m p b) = ∑ i, ∑ j, term a b i j := by
    unfold pair dot linear
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [term,h]
  have both (a b : Triple) :
      2*pair m a (linear m p b) = ∑ i, ∑ j, (term a b i j + term a b j i) := by
    simp only [swap,two_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j => term a b j i)]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [both,both]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : i = j
  · simp [term,h]
  simp [term,h,Ne.symm h,radial,dot,Fin.sum_univ_three]
  rw [separation_symm (p j) (p i)]
  ring

theorem homogeneous (H : Solves m I x v) (ht : t ∈ I) :
    linear m (x t) (x t) = (-2:ℝ) • accel m (x t) := by
  funext i k
  simp only [linear,Pi.smul_apply,smul_eq_mul,accel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp
  next h =>
    have hp := H.apart t ht i j h
    rw [radial,← length_sq,edge_length]
    field_simp
    ring

/-- Differentiate the physical force along *any* placement variation,
including the launch parameter at a fixed observation date. -/
theorem linear_rate {b : Triple}
    (apart : ∀ i j, i ≠ j → 0 < separation (x t i) (x t j))
    (dx : ∀ i k, HasDerivAt (fun r => x r i k) (b i k) t) (i : Body) (k : Fin 3) :
    HasDerivAt (fun r => accel m (x r) i k) (linear m (x t) b i k) t := by
  unfold linear accel
  apply HasDerivAt.fun_sum (A:=fun j r => if i = j then 0 else
    m j * (x r j k - x r i k) / separation (x r i) (x r j)^3)
  intro j _
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; exact hasDerivAt_const _ _
  simp only [h, ↓reduceIte]
  have hp := apart i j h
  have edge (k) := (dx j k).fun_sub (dx i k)
  have dist : HasDerivAt (fun r => separation (x r i) (x r j))
      (radial (x t) b i j / separation (x t i) (x t j)) t := by
    let q := fun r => x r j - x r i
    have pos : 0 < Real.sqrt (dot (q t) (q t)) := by
      change 0 < length3 (x t j-x t i)
      rwa [edge_length]
    have a := dot_deriv (p:=q) (q:=q) (u:=b j-b i) (v:=b j-b i) edge edge
    simp_rw [← edge_length]
    apply (a.sqrt (Real.sqrt_pos.mp pos).ne').congr_deriv
    rw [show dot (b j-b i) (q t) = dot (q t) (b j-b i) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    change (_ + _) / (2 * _) = dot (q t) (b j-b i) / Real.sqrt (dot (q t) (q t))
    ring
  apply (((edge k).const_mul (m j)).fun_div (dist.fun_pow 3) (pow_ne_zero _ hp.ne')).congr_deriv
  norm_num
  field_simp

theorem time_tangent (H : Solves m I x v) :
    Tangent m I x v (fun t => accel m (x t)) :=
  ⟨H.gravity,fun t ht => linear_rate (H.apart t ht) (H.velocity t ht)⟩

/-- The variational dynamics preserve the mass-weighted symplectic pairing. -/
theorem wronskian (A : Tangent m I x u w) (B : Tangent m I x y z)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    pair m (u t) (z t) - pair m (w t) (y t) =
    pair m (u s) (z s) - pair m (w s) (y s) := by
  let f := fun r => pair m (u r) (z r) - pair m (w r) (y r)
  have d (r) (hr : r ∈ I) : HasDerivAt f 0 r := by
    apply ((rate (m:=m) (A.position r hr) (B.velocity r hr)).fun_sub
      (rate (A.velocity r hr) (B.position r hr))).congr_deriv
    rw [symmetric,pair_comm m (linear m (x r) (u r))]
    ring
  exact ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv) ht hs

def deltaD (m : Body → ℝ) (p v u w : Triple) := pair m v u + pair m p w
def deltaE (m : Body → ℝ) (p v u w : Triple) := pair m v w - pair m (accel m p) u

/-- With `u = δx` and `w = δv` the right side uses only endpoint variations
of the dilation moment and the initial energy variation. -/
theorem endpoint (H : Solves m I x v) (A : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    pair m (v t) (u t) - pair m (v s) (u s) =
      2*(deltaD m (x t) (v t) (u t) (w t) - deltaD m (x s) (v s) (u s) (w s)) -
      3*(t-s)*deltaE m (x s) (v s) (u s) (w s) := by
  let e := deltaE m (x s) (v s) (u s) (w s)
  let f := fun r => pair m (v r) (u r) + 2*pair m (x r) (w r) - 3*e*r
  have d (r) (hr : r ∈ I) : HasDerivAt f 0 r := by
    have a := rate (m:=m) (H.gravity r hr) (A.position r hr)
    have b := rate (m:=m) (H.velocity r hr) (A.velocity r hr)
    have c := wronskian (time_tangent H) A ho hc hs hr
    have k : pair m (x r) (linear m (x r) (u r)) =
        -2 * pair m (accel m (x r)) (u r) := by
      rw [symmetric,homogeneous H hr,pair_comm m (u r)]
      simp only [pair,dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    apply ((a.fun_add (b.const_mul 2)).fun_sub ((hasDerivAt_id' r).const_mul (3*e))).congr_deriv
    unfold e deltaE
    linarith only [c,k]
  have same : f t = f s := ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv) ht hs
  unfold f e at same
  unfold deltaD
  linarith only [same]

end ThreeBody.LaunchVariation
