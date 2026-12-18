module

public import ThreeBody.ReturnSpin
public import ThreeBody.Recenter
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-127. The clock and the axial rotation share a single
conserved row at fixed energy. After quotienting by both, control
the remaining shear by at most one increment per binary digit. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnPhaseLoss
open LaunchVariation VirialClock ReturnSpin Set

variable {m : Body → ℝ} {I : Set ℝ} {x v u w : Path 3} {s t : ℝ}

/-- Register the output against any representative with the same
axial shape variation. The energy of the variation need not be fixed. -/
theorem axial (a : Solves m I x v) (b : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (e : V3) {J : ℝ} (ne : J ≠ 0) (jt : dot e (angular m (x t) (v t)) = J)
    {y z : Triple} {q : ℝ}
    (ut : u t = y + q • turn e (x t)) (wt : w t = z + q • turn e (v t)) :
    q = (beta m (x s) (v s) (u s) (w s) -
      3*(t-s)*deltaE m (x s) (v s) (u s) (w s) - beta m (x t) (v t) y z) / J := by
  have rate : beta m (x t) (v t) (u t) (w t) =
      beta m (x s) (v s) (u s) (w s) - 3*(t-s)*deltaE m (x s) (v s) (u s) (w s) := by
    unfold beta
    linarith only [LaunchVariation.endpoint a b ho hc hs ht]
  rw [ut,wt,ReturnSpin.split,jt] at rate
  exact (eq_div_iff ne).mpr (by linarith only [rate])

section Shear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X` and `Z` are the two transported columns, `p` reads the
time coefficient in a bounded splitting. Neither the complement
nor `p` has to be transported. -/
theorem increment (A : E →L[ℝ] E) (p : E →L[ℝ] ℝ) (X Z r : E)
    (a b : ℝ) (time : p (A X) = 1) (spin : p (A Z) = 0) :
    |p (A (a • X + b • Z + r)) - a| ≤ ‖p‖ * (‖A‖ * ‖r‖) := by
  simp only [map_add,map_smul,time,spin,smul_eq_mul,mul_one,mul_zero,add_zero,
    add_sub_cancel_left]
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))

/-- The reduced column is nonexpanding in the chosen quotient norm.
Only dyadic bounds on the coupling into time are needed. -/
theorem shear (a r : ℕ → ℝ) (n : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (nonneg : ∀ i, 0 ≤ r i) (step : ∀ i, r (i+1) ≤ r i)
    (dyadic : ∀ j ≤ n, ∀ i, |a (i+2^j) - a i| ≤ B * r i) :
    ∀ k ≤ 2^n, ∀ i, |a (i+k) - a i| ≤ (n+1:ℝ) * B * r i := by
  have mono := antitone_nat_of_succ_le step
  induction n with
  | zero =>
    intro k hk i
    rw [pow_zero] at hk
    rcases Nat.eq_zero_or_pos k with h|h
    · simpa [h] using mul_nonneg hb (nonneg i)
    · have e : k = 2^0 := by omega
      simpa [e] using dyadic 0 le_rfl i
  | succ n ih =>
    have prev := ih (fun j hj => dyadic j (Nat.le_succ_of_le hj))
    intro k hk i
    rw [Nat.cast_succ]
    by_cases small : k ≤ 2^n
    · linarith [prev k small i,mul_nonneg hb (nonneg i)]
    rw [pow_succ] at hk
    have d := dyadic n (Nat.le_succ n) (i+(k-2^n))
    rw [add_assoc,Nat.sub_add_cancel (le_of_not_ge small)] at d
    have le := mul_le_mul_of_nonneg_left (mono (Nat.le_add_right i (k-2^n))) hb
    linarith [prev (k-2^n) (by omega) i,abs_sub_le (a (i+k)) (a (i+(k-2^n))) (a i)]

end Shear

section Actions
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Center the phase at the frequency of *each* starting action.
Subtracting a single translation instead would miss its derivative. -/
theorem compensated (F : E × E → E × E) (ω : E → E) (x : E × E)
    (A : E × E →L[ℂ] E × E) (B : E →L[ℂ] E) (t : ℂ)
    {R M : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (df : HasFDerivAt F A x) (dw : HasFDerivAt ω B x.2)
    (hol : ∀ v : E × E, ‖v‖ = 1 → DiffContOnCl ℂ
      (fun z : ℂ => let y := x + z • v; F y - (y.1 + t • ω y.2, y.2)) (ball 0 R))
    (drift : ∀ y ∈ sphere x R, ‖F y - (y.1 + t • ω y.2, y.2)‖ ≤ M)
    (v : E × E) :
    ‖A v - (v.1 + t • B v.2, v.2)‖ ≤ M/R * ‖v‖ := by
  have fst := hasFDerivAt_fst (𝕜 := ℂ) (p := x)
  have snd := hasFDerivAt_snd (𝕜 := ℂ) (p := x)
  have ref := (fst.add ((dw.comp x snd).const_smul t)).prodMk snd
  have bound := Recenter.transport hr hm (df.sub ref) hol drift
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

end Actions
end ThreeBody.ReturnPhaseLoss
