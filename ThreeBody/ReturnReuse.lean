module

public import ThreeBody.PlanetaryBlocks
public import ThreeBody.Equilateral
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-239. Mark a relative return's translation, not its linear part.
One nearly nonexpanding ball controls all coefficients needed at every
restart. The number of returns need not be a power of two. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnReuse
open Metric PlanetaryBlocks

-- The two columns below use the same radial and tangential
-- coefficients. Every pair square is independent of the mass split.
theorem triangle (s t : ℝ) :
    let x : V3 := s • ![1,1,0] + t • ![1/2,-1/2,1]
    let y : V3 := s • ![1,0,1] + t • ![-1/2,-1,1/2]
    let r := 2*s^2 + 3*t^2/2
    dot x x = r ∧ dot y y = r ∧ dot (y-x) (y-x) = r := by
  simp [dot, Fin.sum_univ_three]
  constructor
  · ring
  constructor <;> ring

theorem same_force (μ : ℝ) (r : Sides) (h : Equilateral r) :
    force ![3-2*μ,μ,μ] r = force ![1,1,1] r := by
  rw [equilateral_force _ h, equilateral_force _ h]
  simp [totalMass]
  ring_nf

theorem gravity (m : Body → ℝ) (p : Triple) (R : V3 →ₗ[ℝ] V3)
    (iso : ∀ x, dot (R x) (R x) = dot x x) (i : Body) :
    accel m (fun j => R (p j)) i = R (accel m p i) := by
  have form (x : Triple) : accel m x i =
      ∑ j, if i = j then 0 else (m j / separation (x i) (x j)^3) • (x j - x i) := by
    ext k
    simp only [accel, Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  have dist (x y : V3) : separation (R x) (R y) = separation x y := by
    rw [← edge_length, ← edge_length x y, ← map_sub, length3, iso, length3]
  simp only [form, map_sum, apply_ite R, map_zero, map_smul, map_sub, dist]

-- P is the physical advance, R the fixed rotation, D the derotated
-- return in physical coordinates. Only reachable points are required.
theorem restore {X : Type} (P R D : X → X) (x : X) (n : ℕ)
    (step : ∀ i < n, P (D^[i] x) = R (D^[i+1] x))
    (comm : ∀ i < n, P (R^[i] (D^[i] x)) = R^[i] (P (D^[i] x))) :
    P^[n] x = R^[n] (D^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      (fun i hi => comm i (Nat.lt_succ_of_lt hi))
    rw [Function.iterate_succ_apply' P, h, comm n n.lt_succ_self, step n n.lt_succ_self,
      Function.iterate_succ_apply R]

section Disk
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

def marked (F : E → E) (a : E) : ℕ → ℂ → E
  | 0, z => z • a
  | n+1, z => F (marked F a n z) - F 0 + z • F 0

theorem actual (F : E → E) (a : E) (n : ℕ) : marked F a n 1 = F^[n] a := by
  induction n with
  | zero => simp [marked]
  | succ n ih => simp [marked, ih, Function.iterate_succ_apply']

variable {F : E → E} {a : E} {ε : ℝ}

-- The linearization can be at the actual launch, not the proposed
-- centre. Pay the same uniform remainder once for each endpoint.
theorem tidal (D : E →L[ℂ] E) (b : E) {δ : ℝ}
    (err : ∀ x ∈ ball (0 : E) 1, ‖F x - (b + D x)‖ ≤ δ)
    (drift : ‖b‖ + δ ≤ ε) (gain : ‖D‖ + 2 * δ ≤ 1 + ε) :
    ‖F 0‖ ≤ ε ∧ ∀ x ∈ ball (0 : E) 1, ‖F x - F 0‖ ≤ 1 + ε := by
  have h := err 0 (mem_ball_self (by norm_num))
  rw [map_zero,add_zero] at h
  constructor
  · linarith [norm_le_norm_sub_add (F 0) b]
  intro x hx
  have dx : ‖D x‖ ≤ ‖D‖ := (D.le_opNorm x).trans (mul_le_of_le_one_right
    (norm_nonneg _) (by rw [mem_ball,dist_zero_right] at hx; exact hx.le))
  have e := norm_sub_le_norm_sub_add_norm_sub (F x) (b + D x) (F 0)
  have t := norm_sub_le_norm_sub_add_norm_sub (b + D x) b (F 0)
  rw [add_sub_cancel_left, norm_sub_rev b] at t
  linarith [err x hx]

theorem tube (he : 0 ≤ ε) (small : ‖a‖ ≤ 1/16) (shift : ‖F 0‖ ≤ ε)
    (hol : DifferentiableOn ℂ F (ball 0 1))
    (image : ∀ x ∈ ball (0 : E) 1, ‖F x - F 0‖ ≤ 1 + ε)
    (n : ℕ) (budget : n * ε ≤ 1/8) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ‖marked F a n z‖ ≤ 1/8 + 3 * (n * ε) ∧ DifferentiableAt ℂ (marked F a n) z := by
  induction n with
  | zero =>
    refine ⟨?_, (differentiableAt_id.smul (differentiableAt_const a))⟩
    rw [marked, norm_smul]
    push_cast
    nlinarith [mul_le_mul hz small (norm_nonneg a) (by norm_num : (0:ℝ) ≤ 2)]
  | succ n ih =>
    push_cast at budget ⊢
    obtain ⟨b,d⟩ := ih (by linarith)
    have inside : marked F a n z ∈ ball (0 : E) 1 := by
      rw [mem_ball,dist_zero_right]
      linarith
    have sch := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1 + ε) hol
      (fun x hx => by rw [mem_closedBall, dist_eq_norm_sub]; exact image x hx) inside
    rw [dist_eq_norm_sub,dist_zero_right,div_one] at sch
    refine ⟨?_, ((hol.differentiableAt (isOpen_ball.mem_nhds inside) |>.comp z d).sub_const
      (F 0)).add (differentiableAt_id.smul (differentiableAt_const (F 0)))⟩
    rw [marked]
    apply (norm_add_le ..).trans
    rw [norm_smul]
    have one : ‖marked F a n z‖ ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left one he,
      mul_le_mul hz shift (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem readout (he : 0 ≤ ε) (small : ‖a‖ ≤ 1/16) (shift : ‖F 0‖ ≤ ε)
    (hol : DifferentiableOn ℂ F (ball 0 1))
    (image : ∀ x ∈ ball (0 : E) 1, ‖F x - F 0‖ ≤ 1 + ε)
    (n : ℕ) (budget : n * ε ≤ 1/8) (g : E → G) {B : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (bd : ∀ x ∈ ball (0 : E) 1, ‖g x‖ ≤ B)
    (q : ℕ) :
    ‖(∑ i ∈ Finset.range q, PlanetaryBlocks.coeff (g ∘ marked F a n) i) -
      g (F^[n] a)‖ ≤ 2*B / 2^q := by
  have disk (z : ℂ) (hz : ‖z‖ ≤ 2) :
      marked F a n z ∈ ball (0 : E) 1 ∧ DifferentiableAt ℂ (marked F a n) z := by
    obtain ⟨b,d⟩ := tube he small shift hol image n budget z hz
    exact ⟨by rw [mem_ball,dist_zero_right]; linarith, d⟩
  have diff : DifferentiableOn ℂ (g ∘ marked F a n) (closedBall 0 2) := by
    intro z hz
    obtain ⟨b,d⟩ := disk z (by simpa [mem_closedBall] using hz)
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds b)).comp z d).differentiableWithinAt
  rw [← actual]
  exact normal_tail (diff.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz => bd _ (disk z (by simpa [mem_sphere] using (mem_sphere.mp hz).le)).1) q
end Disk

-- In the truncated algebra, all monomials are pulled back by the
-- same substitution. Evaluate only after taking its integer power.
open Matrix in
theorem substitute {ι J : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup J] [Module ℂ J] (T : J →ₗ[ℂ] J) (v : ι → J)
    (A : Matrix ι ι ℂ) (pull : ∀ i, T (v i) = ∑ j, A i j • v j)
    (eval : J →ₗ[ℂ] ℂ) (n : ℕ) (i : ι) :
    eval (T^[n] (v i)) = ((A ^ n) *ᵥ (fun j => eval (v j))) i := by
  induction n generalizing eval with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    change (eval.comp T) (T^[n] (v i)) = _
    rw [ih, ← mulVec_mulVec]
    congr 2
    funext j
    simp [pull, mulVec, dotProduct]

-- The row phase and lag phase need not add to less than a period.
-- Use the readout over their sum, and split the integer powers only.
open Matrix in
theorem separate {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (g : ι → ℂ) (r s : ℕ) :
    g ⬝ᵥ ((A ^ (r+s)) *ᵥ v) =
      ∑ i, ((A ^ r) *ᵥ v) i * (g ᵥ* (A ^ s)) i := by
  rw [add_comm r, pow_add, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_comm]
  rfl

end ThreeBody.ReturnReuse
