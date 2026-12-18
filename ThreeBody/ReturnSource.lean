module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Telescope by moving the source, with the target fixed.
The bound for a long word is linear in the number of source defects.
The approximations need not be iterates or admit inverses. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnSource

variable {N : ℕ} {ε B r : ℝ}

section State
variable {E : Type*} [PseudoMetricSpace E]

theorem sweep (y : ℕ → E) (k : ℕ) (localError : ∀ i < k, dist (y i) (y (i+1)) ≤ ε) :
    dist (y 0) (y k) ≤ k*ε := by
  apply (dist_le_range_sum_dist y k).trans
  simpa using Finset.sum_le_sum (s := Finset.range k)
    (fun i hi => localError i (Finset.mem_range.mp hi))

/-- `x` is the exact orbit, `z` the reference. `Y i k` is a candidate
for target `k`, evaluated at the exact source `x i`. The recurrence
only needs to hold up to a possible first exit. -/
theorem state (x z : ℕ → E) (Y : ℕ → ℕ → E) (he : 0 ≤ ε)
    (diag : ∀ k ≤ N, Y k k = x k)
    (start : ∀ k ≤ N, dist (Y 0 k) (z k) ≤ B)
    (step : ∀ k ≤ N, ∀ i < k, dist (x i) (z i) < r →
      dist (Y i k) (Y (i+1) k) ≤ ε)
    (room : B + N*ε < r) :
    ∀ k ≤ N, dist (x k) (z k) < r ∧ dist (Y 0 k) (x k) ≤ k*ε := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have err := sweep (fun i => Y i k) k (ε := ε)
      (fun i hi => step k hk i hi (ih i hi (hi.le.trans hk)).1)
    rw [diag k hk] at err
    refine ⟨(dist_triangle_left _ _ (Y 0 k)).trans_lt ?_,err⟩
    linarith [start k hk, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ N) he]

end State

section Products
variable {R : Type*} [NormedRing R]

/-- `U` is the true prefix, `A` a single factor. `W i k` estimates a
suffix starting at `i`. The only size bound on the estimates is at
source zero. In particular the true prefix bound is a conclusion. -/
theorem response (U A : ℕ → R) (W : ℕ → ℕ → R) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (init : U 0 = 1) (next : ∀ i < N, U (i+1) = A i * U i)
    (diag : ∀ k ≤ N, W k k = 1) (start : ∀ k ≤ N, ‖W 0 k‖ ≤ B)
    (step : ∀ k ≤ N, ∀ i < k, ‖W i k - W (i+1) k * A i‖ ≤ ε)
    (room : N*ε ≤ 1/2) :
    ∀ k ≤ N, ‖U k‖ ≤ 2*B ∧ ‖W 0 k - U k‖ ≤ k*(ε*(2*B)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have err := sweep (fun i => W i k * U i) k (ε := ε*(2*B)) (by
      intro i hi
      rw [dist_eq_norm,next i (hi.trans_le hk),← mul_assoc,← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul (step k hk i hi)
        (ih i hi (hi.le.trans hk)).1 (norm_nonneg _) he))
    rw [init,mul_one,diag k hk,one_mul,dist_eq_norm] at err
    refine ⟨?_,err⟩
    have small := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ N) he).trans room
    rw [norm_sub_rev] at err
    linarith [norm_le_norm_sub_add (U k) (W 0 k),start k hk,
      mul_le_mul_of_nonneg_right small hb]

end Products

section Pieces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Concatenate Taylor charts at dyadic cuts. `L i k` transports the
linear part from cut `i` to cut `k` in real reference coordinates
complexified. Its bound is on subintervals, not a power of a step bound. -/
theorem pieces (u : ℕ → E) (L : ℕ → ℕ → E →L[ℂ] E)
    {M d : ℝ} (hm : 0 ≤ M) (he : 0 ≤ ε)
    (diag : ∀ k ≤ N, L k k = 1)
    (comp : ∀ k ≤ N, ∀ i < k, L i k = (L (i+1) k).comp (L i (i+1)))
    (bound : ∀ k ≤ N, ∀ i ≤ k, ‖L i k‖ ≤ M) (init : ‖u 0‖ ≤ d)
    (step : ∀ i < N, ‖u i‖ < r → ‖L i (i+1) (u i) - u (i+1)‖ ≤ ε)
    (room : M*d + N*(M*ε) < r) :
    ∀ k ≤ N, ‖u k‖ < r := by
  have h := state u (fun _ => 0) (fun i k => L i k (u i)) (mul_nonneg hm he)
    (fun k hk => by rw [diag k hk]; rfl)
    (fun k hk => by
      rw [dist_zero_right]
      exact ((L 0 k).le_opNorm _).trans (mul_le_mul (bound k hk 0 (Nat.zero_le _))
        init (norm_nonneg _) hm))
    (fun k hk i hi hu => by
      rw [dist_zero_right] at hu
      rw [dist_eq_norm,comp k hk i hi,ContinuousLinearMap.comp_apply,← map_sub]
      exact ((L (i+1) k).le_opNorm _).trans (mul_le_mul (bound k hk _ hi)
        (step i (hi.trans_le hk) hu) (norm_nonneg _) hm)) room
  exact fun k hk => by simpa using (h k hk).1

end Pieces

section Jets
open Metric
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On the outer ball the source discrepancy can be large. Only its
jet at the real center has to vanish. -/
structure Vanishes (g : E → F) (m : ℕ) (ρ M : ℝ) : Prop where
  zero : g 0 = 0
  hol : DifferentiableOn ℂ g (ball 0 ρ)
  size : ∀ z ∈ ball (0:E) ρ, ‖g z‖ ≤ M
  jet : g =o[𝓝 0] (fun z => ‖z‖ ^ m)

theorem Vanishes.small {g : E → F} {m : ℕ} {ρ M : ℝ} (h : Vanishes g m ρ M)
    (hm : 0 ≤ M) (hr : r < ρ) {z : E} (hz : ‖z‖ < r) :
    ‖g z‖ ≤ M*(r/ρ)^(m+1) := by
  have hp := (norm_nonneg z).trans (hz.trans hr).le
  have est := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := m) h.hol
    (R₂ := M) (fun u hu => by simpa [h.zero] using h.size u hu)
    (by simpa [h.zero] using h.jet) (z := z) (by simpa using hz.trans hr)
  rw [h.zero,dist_zero_right,dist_zero_right] at est
  exact est.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz.le hp) _) hm)

/-- Finite jet matching implies bounds on the *exact* complex orbit
and its response. Coordinates at each cut are centered at the real
orbit. `S` and `A` may vary by step; no complex prefix bound is input. -/
theorem from_jets {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ℕ → E → E) (A : ℕ → E → R)
    (Y : ℕ → ℕ → E → E) (W : ℕ → ℕ → E → R)
    (x : ℕ → E) (U : ℕ → R)
    {m : ℕ} {ρ M d : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (pos : 0 < r) (hr : r < ρ)
    (step : ∀ i < N, x (i+1) = S i (x i))
    (init : U 0 = 1) (rate : ∀ i < N, U (i+1) = A i (x i) * U i)
    (diag : ∀ k ≤ N, ∀ u, Y k k u = u ∧ W k k u = 1)
    (size : ∀ k ≤ N, ‖Y 0 k (x 0)‖ ≤ d ∧ ‖W 0 k (x 0)‖ ≤ B)
    (left : ∀ k ≤ N, ∀ i < k, Vanishes (fun u => Y i k u - Y (i+1) k (S i u)) m ρ M)
    (right : ∀ k ≤ N, ∀ i < k,
      Vanishes (fun u => W i k u - W (i+1) k (S i u) * A i u) m ρ M)
    (stay : d + N*(M*(r/ρ)^(m+1)) < r) (room : N*(M*(r/ρ)^(m+1)) ≤ 1/2) :
    ∀ k ≤ N, ‖x k‖ < r ∧ ‖U k‖ ≤ 2*B := by
  have hp := pos.trans hr
  have he : 0 ≤ M*(r/ρ)^(m+1) := by positivity
  have track := state x (fun _ => 0) (fun i k => Y i k (x i)) he
    (fun k hk => (diag k hk _).1)
    (fun k hk => by simpa using (size k hk).1)
    (fun k hk i hi hu => by
      rw [dist_zero_right] at hu
      rw [dist_eq_norm,step i (hi.trans_le hk)]
      exact (left k hk i hi).small hm hr hu) stay
  have near (i) (hi : i ≤ N) : ‖x i‖ < r := by simpa using (track i hi).1
  have growth := response U (fun i => A i (x i)) (fun i k => W i k (x i)) hb he init rate
    (fun k hk => (diag k hk _).2) (fun k hk => (size k hk).2)
    (fun k hk i hi => by
      rw [step i (hi.trans_le hk)]
      exact (right k hk i hi).small hm hr (near i (hi.le.trans hk))) room
  exact fun k hk => ⟨near k hk,(growth k hk).1⟩

end Jets
end ThreeBody.ReturnSource
