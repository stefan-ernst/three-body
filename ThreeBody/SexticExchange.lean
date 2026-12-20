module

public import ThreeBody.ResonanceLayer
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-164 / R17g. The two harmonics on the split plane and a
necessary bound for a single approximate adjoint on a time interval. -/
@[expose] public noncomputable section
namespace ThreeBody.SexticExchange
open Set

def volume {K : Type*} [CommRing K] (a b c d e f g h i : K) :=
  a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)

/-- Last arithmetic step only. The two Lie exponentials giving the
three rows are computed externally in research/r17g.py. -/
theorem residue :
    volume (76 : ZMod 1033) 312 807 884 272 852 59 530 998 = 948 ∧
    (948 : ZMod 1033) ≠ 0 := by decide +kernel

/-- Resonant quartic generators add multiples of the split to the
degree-six exchange rows. -/
theorem gauge {K : Type*} [CommRing K] (a b c d e f g h i r s : K) :
    volume a b c (d+r*a) (e+r*b) (f+r*c) (g+s*a) (h+s*b) (i+s*c) =
    volume a b c d e f g h i := by unfold volume; ring

/-- No real interior direction kills both harmonic coefficients. The
two rows may be evaluated in independently scaled complex eigenbases. -/
theorem survives {K : Type*} [Field K] {a b c d e f g h i x y z : K}
    (rank : volume a b c d e f g h i ≠ 0) (vertical : x ≠ 0)
    (split : a*x+b*y+c*z = 0) :
    d*x+e*y+f*z ≠ 0 ∨ g*x+h*y+i*z ≠ 0 := by
  by_contra! bad
  apply mul_ne_zero rank vertical
  unfold volume
  linear_combination (e*i-f*h)*split + (c*h-b*i)*bad.1 + (b*f-c*e)*bad.2

/-- A slow step expands the unstable coordinate by at least four
before perturbation. The other block is nonexpanding up to a factor
two (it includes a nilpotent drift). -/
theorem doubling (u v : ℕ → ℝ) (n : ℕ) (start : u 0 = 1) (rest : v 0 = 0)
    (size : ∀ j, 0 ≤ v j)
    (step : ∀ j < n,
      4*u j - (|u j|+v j)/2 ≤ u (j+1) ∧
      v (j+1) ≤ 2*v j + (|u j|+v j)/2) :
    2^n ≤ u n ∧ v n ≤ u n := by
  induction n with
  | zero => simp [start,rest]
  | succ n ih =>
    obtain ⟨hu,hv⟩ := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    have h := step n (Nat.lt_succ_self n)
    rw [abs_of_nonneg ((size n).trans hv)] at h
    rw [pow_succ]
    constructor <;> linarith [size n]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A small adjoint defect on the actual linearization controls every
variation. No periodicity, commutation or exact frame inverse assumed. -/
theorem adjoint {T M ε : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M) (he : 0 ≤ ε)
    (small : M*T*ε ≤ 1/4)
    (P Q D A : ℝ → E →L[ℝ] E) (x : ℝ → E)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (A t (x t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt Q (D t) t)
    (left : ∀ t ∈ Icc 0 T, ‖1 - P t * Q t‖ ≤ 1/4)
    (bound : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ M)
    (init : ‖Q 0‖ ≤ M)
    (err : ∀ t ∈ Ico 0 T, ‖D t + Q t * A t‖ ≤ ε) :
    ‖x T‖ ≤ 2*M^2*‖x 0‖ := by
  have cont : ContinuousOn x (Icc 0 T) :=
    fun t h => (dx t h).continuousAt.continuousWithinAt
  obtain ⟨s,hs,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cont.norm
  have diff (t : ℝ) (h : t ∈ Icc 0 T) :
      HasDerivAt (fun r => Q r (x r)) ((D t + Q t * A t) (x t)) t := by
    apply ((dq t h).clm_apply (dx t h)).congr_deriv
    simp
  have gain (t : ℝ) (h : t ∈ Ico 0 T) :
      ‖(D t + Q t * A t) (x t)‖ ≤ ε*‖x s‖ :=
    ((D t + Q t * A t).le_opNorm _).trans
      (mul_le_mul (err t h) (peak (Ico_subset_Icc_self h)) (norm_nonneg _) he)
  have change := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t h => (diff t h).hasDerivWithinAt) gain s hs
  rw [sub_zero] at change
  have q : ‖Q s (x s)‖ ≤ M*‖x 0‖ + ε*‖x s‖*T := by
    have start := ((Q 0).le_opNorm (x 0)).trans
      (mul_le_mul_of_nonneg_right init (norm_nonneg _))
    linarith [norm_le_norm_sub_add (Q s (x s)) (Q 0 (x 0)),
      mul_le_mul_of_nonneg_left hs.2 (mul_nonneg he (norm_nonneg (x s)))]
  have rem := ((1-P s * Q s).le_opNorm (x s)).trans
    (mul_le_mul_of_nonneg_right (left s hs) (norm_nonneg _))
  change ‖x s - P s (Q s (x s))‖ ≤ 1/4*‖x s‖ at rem
  have p := ((P s).le_opNorm (Q s (x s))).trans
    (mul_le_mul (bound s hs) q (norm_nonneg _) hm)
  refine (show ‖x T‖ ≤ ‖x s‖ from peak (right_mem_Icc.mpr ht)).trans ?_
  linarith only [p,rem,norm_le_norm_sub_add (x s) (P s (Q s (x s))),
    mul_le_mul_of_nonneg_right small (norm_nonneg (x s))]

end ThreeBody.SexticExchange
