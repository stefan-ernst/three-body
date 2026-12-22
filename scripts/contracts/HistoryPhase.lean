import ThreeBody.HistoryPhase
import Mathlib.Tactic.NormNum

namespace Review.HistoryPhase

theorem reduction {R : Type*} [Ring R] (D B E X Y J F L : R)
    (fast : F = E + (D*X-X*D) - J) :
    (D+B+E)*(1+(X+Y)) - (F+L) - (1+(X+Y))*(D+B+J) =
      D*Y-Y*D + (B+E)*(X+Y) - (X+Y)*(B+J) - L :=
  ThreeBody.HistoryPhase.conjugate D B E X Y J F L (by
    rw [fast, add_comm J, sub_add_cancel, add_comm E])

theorem budget (defect retained : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, defect (i+1) ≤ defect i / 2)
    (keep : ∀ i < n, retained (i+1) ≤ retained i + defect i) :
    retained n + 2*defect n ≤ retained 0 + 2*defect 0 ∧ 2^n * defect n ≤ defect 0 :=
  ThreeBody.HistoryPhase.reserve defect retained n step keep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Use the actual connection and the differentiated projection laws.
theorem frozen {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (U W : ℝ → R) (P : ι → ℝ → R) (Q : ι → R) (t : ℝ) (B : R)
    (total : ∑ i, P i t = 1)
    (pair : ∀ i j, P i t * P j t = if i = j then P i t else 0)
    (diff : ∀ i j, Q i * P j t + P i t * Q j = if i = j then Q i else 0)
    (motion : ∀ i, HasDerivAt (P i) (Q i) t)
    (block : ∀ i, B * P i t = P i t * B)
    (back : HasDerivAt U (-(U t * ((∑ i, Q i * P i t)+B))) t)
    (forward : HasDerivAt W (((∑ i, Q i * P i t)+B)*W t) t) (k : ι) :
    HasDerivAt (fun s => U s * P k s * W s) 0 t := by
  apply ThreeBody.HistoryPhase.fixed U (P k) W t _ B back _ forward (block k)
  rw [ThreeBody.HistoryPhase.connection (fun i => P i t) Q total pair diff k]
  exact motion k

theorem energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ι → E →L[ℂ] E) (z : ι → ℂ)
    (pair : ∀ i j x, P i (P j x) = if i = j then P i x else 0) (x : E) :
    ∑ i, Real.exp (-2*(z i).re) * ‖P i (∑ j, Complex.exp (z j) • P j x)‖^2 =
      ∑ i, ‖P i x‖^2 :=
  (ThreeBody.HistoryPhase.cancel P z x _ (fun i j => pair i j x) rfl).symm

theorem driftAgain (D G d : ℝ) (neg : D < 0) (hg : 0 < G) (small : d < 7/25) :
    D * (-(G/2)*(7/8*2*d*(24/25))*(24/25) + G*(7/8*(1-d*(7/25)))*(7/25)) < 0 :=
  ThreeBody.HistoryPhase.curvature D (7/25) (24/25) d G small hg neg (by norm_num)

theorem symmetricSweep (ω v : ℝ → ℝ) (c h σ : ℝ) (hh : 0 ≤ h)
    (first : ∀ t ∈ Set.Icc (c-h) (c+h), HasDerivAt ω (v t) t)
    (second : ∀ t ∈ Set.Icc (c-h) (c+h), ∃ a, HasDerivAt v a t ∧ σ ≤ a) :
    σ*h^2 ≤ ω (c+h) + ω (c-h) - 2*ω c :=
  ThreeBody.HistoryPhase.reflected ω v c h σ hh first second

end Review.HistoryPhase
