import ThreeBody.ClockMinor
import Mathlib.Tactic.Positivity

noncomputable section
namespace Review.ClockMinor
open ThreeBody Finset Polynomial

/-- Actual cleared binary cut, stride `n+1`, half-integral offset. -/
theorem minor (n m : ℕ) (u : Fin (n+1) → ℝ)
    (dep : ∀ i : Fin (n+1), ∑ l, u l *
      ∏ a ∈ range n, (((n:ℝ)+1)*i.val +
        ((a:ℝ)+1 + if a < l.val then 0 else (m:ℝ)+1/2)) = 0) :
    ∀ l, u l = 0 := by
  apply ClockMinor.independent (c := (m:ℝ)+1/2) (by positivity)
    (fun i => ((n:ℝ)+1)*i.val) _ u
  · intro i
    simpa only [ClockMinor.col,eval_prod,eval_add,eval_C,eval_X] using dep i
  · intro i j h
    have eq : (i.val:ℝ) = j.val := mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) h
    exact Fin.ext (by exact_mod_cast eq)

/-- At one node every determinant perturbation in the allowance
is nonzero, with the node independent of the proposal. -/
theorem robust {n : ℕ} (p : ℝ[X]) (x : Fin n → ℝ) (inj : Function.Injective x)
    (deg : p.degree < n) (ε : ℝ)
    (gap : (∑ i, ε * |eval 0 (Lagrange.basis univ x i)|) < |eval 0 p|) :
    ∃ i, ∀ d : ℝ, |eval (x i) p - d| ≤ ε → d ≠ 0 := by
  obtain ⟨i,hi⟩ := ClockMinor.escape p x inj deg ε gap
  refine ⟨i,?_⟩
  rintro _ h rfl
  exact hi.not_ge (by simpa using h)

end Review.ClockMinor
