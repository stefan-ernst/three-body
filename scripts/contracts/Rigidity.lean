import ThreeBody.ReturnFlight
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Review
open ThreeBody.ReturnRigidity

-- A single earlier date must work on the full carrier, for all 18
-- coordinates and all sampled tangent directions at once. The chart
-- remainders, filling and finite-horizon bounds are still inputs.
theorem common_date {M : Set (Fin 18 → ℝ)} (S : M → M) (x : M)
    {Y : Type} (u : Y → M) (v : ℕ → Y → M) (D : ℕ → Y → Fin 18 → ℝ)
    (B δ r e : ℕ → ℝ) (N : ℕ)
    (budget : ∀ n ≥ N, 0 ≤ B n ∧ 0 < r n ∧
      max (3*B n*δ n) ((6*B n*δ n+2*e n)/r n) ≤ 1/(n+1:ℝ) - 1/(n+2:ℝ))
    (net : ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, dist (S^[i] x) y ≤ δ n)
    (lip : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ a b, dist (S^[k] a) (S^[k] b) ≤ B n * dist a b)
    (rem : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ y,
      ‖(S^[k] (v n y)).val - (S^[k] (u y)).val - r n • D k y‖ ≤ e n) :
    ∀ k : ℕ, ∃ i ≤ 2^N, ∀ y,
      dist (S^[k] (u y)) (S^[i] (u y)) ≤ 1/(N+1:ℝ) ∧
      dist (D k y) (D i y) ≤ 1/(N+1:ℝ) := by
  intro k
  refine jets S x Subtype.val u v D (fun n => 2^n) B δ r e (fun n => 1/(n+1:ℝ))
    (fun _ _ => rfl) (fun _ => by positivity) ?_ net lip rem (N+k) (by omega)
    k ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
  intro n hn
  obtain ⟨hb,hr,h⟩ := budget n hn
  refine ⟨Nat.pow_le_pow_right (by decide) (Nat.le_succ _),hb,hr,?_⟩
  rw [show 2*(3*B n*δ n) = 6*B n*δ n by ring, Nat.cast_succ,
    show (n:ℝ)+1+1 = n+2 by ring]
  exact h

-- The spectral estimate must not require any arithmetic premise.
theorem hit_opposite (z : ℂ) (unit : ‖z‖ = 1) (N : ℕ)
    (hit : ∃ i ≤ N, 1 ≤ ‖z^i-1‖) : 1 ≤ N * ‖z-1‖ := divisor unit hit

open ThreeBody Spatial Spatial.Clip BlockArc Set Module

-- The input bound concerns only forward starts on this signed
-- flight. Neither a carrier-wide derivative estimate nor a phase
-- representation may enter as an additional premise.
theorem signed_translation {M : Set Z} [CompactSpace M] (φ : Flow ℝ M) (x : M)
    (a : Input) (rev : Bool) (p v : Path 3)
    (sol : ∀ T ≥ 0, Flight (launch a rev) p v T)
    (track : ∀ t ≥ 0, (φ t x).val = trace rev p v t)
    (h L : ℝ) (hh : 0 < h) (hl : 1 ≤ L)
    (paths : ∀ y z : M, ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = z ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => (γ t).val) (u s) (Icc 0 1) s ∧
        ‖u s‖ ≤ L * dist y z)
    {m : ℕ} (g : Z → Fin m → ℝ) (zero : g (graph a.p a.v) = 0)
    (dg : ∀ y : M, DifferentiableAt ℝ g y) (cg : Continuous (fun y : M => fderiv ℝ g y))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (U : M → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ y : M, fderiv ℝ g y (field a.m y) = U y (g y))
    (f : ℕ → Z → Z) (agree : ∀ k (y : M), f k y = (φ (k*h) y).val)
    (df : ∀ k (y : M), DifferentiableAt ℝ (f k) y)
    (cf : ∀ k, Continuous (fun y : M => fderiv ℝ (f k) y))
    (N : ℕ) (b C : ℝ) (hb₀ : 0 ≤ b) (hc : 1 ≤ C)
    (growth : ∀ k i : ℕ, ∀ u : Z, fderiv ℝ g (trace rev p v (i*h)) u = 0 →
      ‖fderiv ℝ (f k) (trace rev p v (i*h)) u‖ ≤ C * (1+k*h)^b * ‖u‖)
    (visits : ∀ n ≥ N, ∀ y : M, ∃ i : ℕ, i ≤ 2^n ∧
      3*(C*(1+(2:ℝ)^(n+1)*h)^b*L)*(n+2:ℝ)^2 * dist (trace rev p v (i*h)) y.val ≤ 1) :
    ∃ _g : AddCommGroup M, IsTopologicalAddGroup M ∧ x = 0 ∧
      ∃ w : ContinuousAddMonoidHom ℝ M, DenseRange (fun i : ℕ => w (i*h)) ∧
        (∀ t y, φ t y = w t + y) ∧
        ∀ t ≥ 0, pos (w t).val = p t ∧ vel (w t).val = sign rev • v t := by
  let B (n : ℕ) := C * (1+(2:ℝ)^(n+1)*h)^b
  have hb (n : ℕ) (_ : n ≥ N) : 1 ≤ B n :=
    one_le_mul_of_one_le_of_one_le hc
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hb₀)
  have along : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ i : ℕ, ∀ u : Z,
      fderiv ℝ g (trace rev p v (i*h)) u = 0 →
      ‖fderiv ℝ (f k) (trace rev p v (i*h)) u‖ ≤ B n * ‖u‖ := by
    intro n _ k hk i u ker
    apply (growth k i u ker).trans
    have c := zero_le_one.trans hc
    have cap : (k:ℝ) ≤ 2^(n+1) := by exact_mod_cast hk
    unfold B
    gcongr
  obtain ⟨grp,top,hx,w,dense,hxw,act⟩ :=
    ReturnGroup.flight φ x a rev p v sol track h hh paths hl g zero dg cg rank U cu law
      f agree df cf N B hb along visits
  refine ⟨grp,top,hx,w,dense,act,fun t ht => ?_⟩
  rw [hxw t ht]
  exact ⟨rfl,rfl⟩

end Review
