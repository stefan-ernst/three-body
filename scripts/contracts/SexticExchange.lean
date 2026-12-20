import ThreeBody.SexticExchange
import Mathlib.Tactic.Ring

namespace Review.Sextic
open ThreeBody Set

-- Expand the three rows independently of the determinant convention.
theorem image :
    (76 : ZMod 1033)*(272*998-852*530) + 312*(852*59-884*998) +
      807*(884*530-272*59) ≠ 0 :=
  SexticExchange.residue.1.trans_ne SexticExchange.residue.2

theorem independent {a b c d e f g h i x y z : ℂ}
    (rank : a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g) ≠ 0)
    (vertical : x ≠ 0) (split : a*x+b*y+c*z = 0) (r s : ℂ) :
    (d+r*a)*x+(e+r*b)*y+(f+r*c)*z ≠ 0 ∨
    (g+s*a)*x+(h+s*b)*y+(i+s*c)*z ≠ 0 := by
  apply SexticExchange.survives _ vertical split
  rw [SexticExchange.gauge]
  exact rank

theorem expand (u v : ℕ → ℝ) (n : ℕ) (start : u 0 = 1) (rest : v 0 = 0)
    (size : ∀ j, 0 ≤ v j)
    (step : ∀ j < n,
      4*u j - (|u j|+v j)/2 ≤ u (j+1) ∧
      v (j+1) ≤ 2*v j + (|u j|+v j)/2) :
    2^n ≤ u n :=
  (SexticExchange.doubling u v n start rest size step).1

-- The offered adjoint is tested at B (the seed), not A (the true field).
theorem seed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T M ε δ : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (small : M*T*(ε+M*δ) ≤ 1/4)
    (P Q D A B : ℝ → E →L[ℝ] E) (x : ℝ → E)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (A t (x t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt Q (D t) t)
    (left : ∀ t ∈ Icc 0 T, ‖1-P t*Q t‖ ≤ 1/4)
    (hp : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ M)
    (hq : ∀ t ∈ Icc 0 T, ‖Q t‖ ≤ M)
    (err : ∀ t ∈ Ico 0 T, ‖D t+Q t*B t‖ ≤ ε)
    (near : ∀ t ∈ Ico 0 T, ‖A t-B t‖ ≤ δ) :
    ‖x T‖ ≤ 2*M^2*‖x 0‖ := by
  refine SexticExchange.adjoint ht hm (add_nonneg he (mul_nonneg hm hd)) small
    P Q D A x dx dq left hp (hq 0 (left_mem_Icc.mpr ht)) ?_
  intro t h
  rw [show D t + Q t * A t = (D t + Q t * B t) + Q t * (A t - B t) by
    rw [mul_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add (err t h) ((norm_mul_le ..).trans
    (mul_le_mul (hq t (Ico_subset_Icc_self h)) (near t h) (norm_nonneg _) hm)))

end Review.Sextic
