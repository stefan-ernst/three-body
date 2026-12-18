module

public import ThreeBody.ReturnBoxes
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Compare products at nearby starting points. The derivative
of a single step is corrected by a connection at both ends. Only its
defect is summed over time, not the endpoint corrections. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnConnection
open Set
variable {R : Type*} [NormedRing R]

/-- A real almost-isometry gives both forward and inverse bounds.
Apply to the squared length of a transported vector. -/
theorem length_control {N : ℕ} {q : ℕ → ℝ} {δ : ℝ}
    (nonneg : ∀ j ≤ N, 0 ≤ q j) (hd : 0 ≤ δ) (room : N*δ ≤ 1/2)
    (step : ∀ j < N, |q (j+1) - q j| ≤ δ*q j) :
    q N ≤ 2*q 0 ∧ q 0 ≤ 2*q N := by
  obtain ⟨k,hk,top⟩ := Finset.exists_max_image (Finset.range (N+1)) q
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have pos := nonneg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have high (j) (hj : j ≤ N) := top j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have endpt (i) (hi : i ≤ N) : q k ≤ 2*q i := by
    let f := fun j => q (min j k) - q (min j i)
    have small (j) (hj : j ∈ Finset.range N) : f (j+1) - f j ≤ δ*q k := by
      have h := Finset.mem_range.mp hj
      have e := abs_le.mp ((step j h).trans (mul_le_mul_of_nonneg_left (high j h.le) hd))
      have := mul_nonneg hd pos
      unfold f
      rcases le_or_gt k j with a|a <;> rcases le_or_gt i j with b|b
      · simp only [min_eq_right a,min_eq_right b,min_eq_right (Nat.le_succ_of_le a),
          min_eq_right (Nat.le_succ_of_le b)]
        linarith
      · simp only [min_eq_right a,min_eq_right (Nat.le_succ_of_le a),
          min_eq_left b.le,min_eq_left (Nat.succ_le_of_lt b)]
        linarith
      · simp only [min_eq_right b,min_eq_right (Nat.le_succ_of_le b),
          min_eq_left a.le,min_eq_left (Nat.succ_le_of_lt a)]
        linarith
      · simp only [min_eq_left a.le,min_eq_left (Nat.succ_le_of_lt a),
          min_eq_left b.le,min_eq_left (Nat.succ_le_of_lt b)]
        linarith
    have s := Finset.sum_le_sum small
    have kn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub] at s
    simp [f,min_eq_right kn,min_eq_right hi] at s
    linarith [mul_le_mul_of_nonneg_right room pos]
  exact ⟨(high N le_rfl).trans (endpt 0 (Nat.zero_le _)),
    (high 0 (Nat.zero_le _)).trans (endpt N le_rfl)⟩

open Complex.HadamardThreeLines in
/-- Apply three-lines to a one-step defect on a complex line. A
polynomial loss of width suffices even for exponentially small defects. -/
theorem defect_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} {b C : ℝ}
    (hz : z ∈ verticalClosedStrip 0 1) (depth : (b+C)*z.re ≤ b/2)
    (hd : DiffContOnCl ℂ f (verticalStrip 0 1))
    (bounded : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ Real.exp (-b))
    (farEdge : ∀ w : ℂ, w.re = 1 → ‖f w‖ ≤ Real.exp C) :
    ‖f z‖ ≤ Real.exp (-b/2) := by
  refine (norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hd bounded
    realEdge farEdge).trans ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith

def corrected (U dU left right : R) := dU + right*U - U*left

/-- `A` follows `U`. `dA` already includes the change of the point
at which the second factor starts. No commutativity or inverse. -/
theorem chain (A dA U dU C₀ C₁ C₂ : R) :
    corrected (A*U) (dA*U + A*dU) C₀ C₂ =
      corrected A dA C₁ C₂ * U + A * corrected U dU C₀ C₁ := by
  simp only [corrected,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
  abel

/-- Jets along one displacement of the start, in local frames at
each intermediate point. `V` stores the suffix products. -/
structure Word (R : Type*) [NormedRing R] (N : ℕ) where
  A : ℕ → R
  dA : ℕ → R
  U : ℕ → R
  dU : ℕ → R
  V : ℕ → R
  C : ℕ → R
  start : U 0 = 1
  fixed : dU 0 = 0
  stop : V N = 1
  next : ∀ j < N, U (j+1) = A j * U j
  rate : ∀ j < N, dU (j+1) = dA j * U j + A j * dU j
  back : ∀ j < N, V (j+1) * A j = V j

namespace Word
variable {N : ℕ} (w : Word R N)

def error (j : ℕ) := corrected (w.A j) (w.dA j) (w.C j) (w.C (j+1))

theorem telescope :
    corrected (w.U N) (w.dU N) (w.C 0) (w.C N) =
      ∑ j ∈ Finset.range N, w.V (j+1) * w.error j * w.U j := by
  let f := fun j => w.V j * corrected (w.U j) (w.dU j) (w.C 0) (w.C j)
  have e (j) (hj : j ∈ Finset.range N) :
      w.V (j+1) * w.error j * w.U j = f (j+1) - f j := by
    have h := Finset.mem_range.mp hj
    unfold f error
    rw [w.next j h,w.rate j h,chain,mul_add,← mul_assoc,← mul_assoc,w.back j h]
    abel
  rw [Finset.sum_congr rfl e,Finset.sum_range_sub]
  simp [f,w.start,w.fixed,w.stop,corrected]

theorem derivative {M c ε : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (front : ∀ j ≤ N, ‖w.U j‖ ≤ M) (back : ∀ j ≤ N, ‖w.V j‖ ≤ M)
    (first : ‖w.C 0‖ ≤ c) (last : ‖w.C N‖ ≤ c)
    (small : ∀ j < N, ‖w.error j‖ ≤ ε) :
    ‖w.dU N‖ ≤ 2*c*M + N*M^2*ε := by
  have sum : ‖corrected (w.U N) (w.dU N) (w.C 0) (w.C N)‖ ≤ N*(M*ε*M) := by
    rw [w.telescope]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ => M*ε*M) ?_).trans_eq (by simp)
    intro j hj
    have h := Finset.mem_range.mp hj
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (back _ h) (small j h)
        (norm_nonneg _) hm)) (front j h.le) (norm_nonneg _) (by positivity))
  have l := (norm_mul_le (w.C N) (w.U N)).trans
    (mul_le_mul last (front N le_rfl) (norm_nonneg _) hc)
  have r := (norm_mul_le (w.U N) (w.C 0)).trans
    (mul_le_mul (front N le_rfl) first (norm_nonneg _) hm)
  unfold corrected at sum
  have aux := norm_le_norm_sub_add (w.dU N) (-(w.C N*w.U N))
  rw [sub_neg_eq_add,norm_neg] at aux
  linarith [norm_le_norm_sub_add (w.dU N + w.C N*w.U N) (w.U N*w.C 0),
    aux]

end Word

/-- A single exit test for the whole family, including every subword.
Rescale the path of starting points to `[0,1]` (or a prefix of it). -/
theorem stay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f df : ℝ → E} {T B M D : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (init : ‖f 0‖ ≤ B) (hd : 0 ≤ D)
    (step : ∀ t ∈ Ico 0 T, ‖f t‖ < M →
      HasDerivAt f (df t) t ∧ ‖df t‖ ≤ D) (room : B + T*D < M) :
    ∀ t ∈ Icc 0 T, ‖f t‖ < M := by
  refine ReturnBoxes.no_exit (M := 1) (δ := B) (F := D) hf zero_le_one hd ?_ (by simpa)
  intro t ht past
  have h (s) (hs : s ∈ Ico 0 t) := step s (Ico_subset_Ico_right ht.2 hs) (past s hs)
  have b := norm_image_sub_le_of_norm_deriv_right_le_segment
    (hf.mono (Icc_subset_Icc_right ht.2)) (fun s hs => (h s hs).1.hasDerivWithinAt)
    (fun s hs => (h s hs).2) t (right_mem_Icc.mpr ht.1)
  rw [sub_zero] at b
  linarith [norm_le_norm_sub_add (f t) (f 0)]

/-- All subintervals start from real products bounded by `B`.
`covers` identifies prefixes and suffixes among the simultaneous
products. No complex long-product estimate is supplied. -/
theorem products [NormedAlgebra ℝ R] {ι : Type} [Fintype ι]
    {N : ι → ℕ} (w : ∀ i, ℝ → Word R (N i)) {T B M c ε L : ℝ}
    (hm : 0 < M) (hc : 0 ≤ c) (he : 0 ≤ ε) (hl : 0 ≤ L)
    (len : ∀ i, (N i : ℝ) ≤ L)
    (init : ∀ i, ‖(w i 0).U (N i)‖ ≤ B) (hb : 0 ≤ B)
    (cont : ∀ i, ContinuousOn (fun t => (w i t).U (N i)) (Icc 0 T))
    (rate : ∀ t ∈ Ico 0 T, ∀ i,
      HasDerivAt (fun s => (w i s).U (N i)) ((w i t).dU (N i)) t)
    (covers : ∀ t ∈ Ico 0 T, ∀ i j, j ≤ N i →
      (∃ a, (w i t).U j = (w a t).U (N a)) ∧
      (∃ b, (w i t).V j = (w b t).U (N b)))
    (localBounds : ∀ t ∈ Ico 0 T, (∀ i, ‖(w i t).U (N i)‖ < M) → ∀ i,
      ‖(w i t).C 0‖ ≤ c ∧ ‖(w i t).C (N i)‖ ≤ c ∧
      ∀ j < N i, ‖(w i t).error j‖ ≤ ε)
    (room : B + T*(2*c*M + L*M^2*ε) < M) :
    ∀ t ∈ Icc 0 T, ∀ i, ‖(w i t).U (N i)‖ < M := by
  let f := fun t i => (w i t).U (N i)
  let df := fun t i => (w i t).dU (N i)
  have step (t) (ht : t ∈ Ico 0 T) (lt : ‖f t‖ < M) :
      HasDerivAt f (df t) t ∧ ‖df t‖ ≤ 2*c*M + L*M^2*ε := by
    refine ⟨hasDerivAt_pi.mpr (rate t ht), (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
    have all := (pi_norm_lt_iff hm).mp lt
    intro i
    obtain ⟨a,b,e⟩ := localBounds t ht all i
    apply ((w i t).derivative hm.le hc he ?_ ?_ a b e).trans
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (len i) (sq_nonneg M)) he)
    · intro j hj
      obtain ⟨k,hk⟩ := (covers t ht i j hj).1
      rw [hk]
      exact (all k).le
    · intro j hj
      obtain ⟨k,hk⟩ := (covers t ht i j hj).2
      rw [hk]
      exact (all k).le
  have bound := stay (f := f) (continuousOn_pi.mpr cont)
    ((pi_norm_le_iff_of_nonneg hb).mpr init) (by positivity) step room
  exact fun t ht => (pi_norm_lt_iff hm).mp (bound t ht)

end ThreeBody.ReturnConnection
