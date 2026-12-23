import ThreeBody.HistoryCompanion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

namespace Review.HistoryCompanion
open Polynomial Finset

-- The candidate centers and scales are chosen before the evaluation point.
theorem select {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (ha : Set.InjOn a s) (hb : Set.InjOn b t)
    (p : ℂ[X]) (q : ι → ℂ[X]) (c : ℂ)
    (hp : p.degree < s.card) (hq : ∀ i ∈ s, (q i).degree < t.card)
    (agree : ∀ i ∈ s, p.eval (a i) = (q i).eval c)
    (unit : p.coeff (s.card-1) = 1) (δ : ℝ)
    (reserve : δ * (∑ j ∈ t, ‖(Lagrange.basis t b j).eval c‖) *
      (∑ i ∈ s, ‖(∏ j ∈ s.erase i, (a i - a j))⁻¹‖) < 1) :
    ∃ i ∈ s, ∃ j ∈ t, δ < ‖(q i).eval (b j)‖ := by
  by_contra! tiny
  exact reserve.not_ge (ThreeBody.HistoryCompanion.probe s t a b ha hb p q c hp hq agree unit tiny)

-- In the large-scale limit, one lower coefficient attains modulus one.
theorem separate (p : ℂ[X]) (mon : p.Monic) (tr : p.nextCoeff = 0)
    (j : ℕ) (lt : j < p.natDegree) (full : ‖p.coeff j‖ = 1) :
    ∃ a ∈ p.roots, ∃ b ∈ p.roots, a ≠ b := by
  apply ThreeBody.HistoryCompanion.split (IsAlgClosed.splits _) mon (by omega) tr
  intro h
  have coef := congrArg (fun q : ℂ[X] => q.coeff j) h
  simp only [coeff_X_pow, ne_of_lt lt, ite_false] at coef
  simp [coef] at full

theorem coupling {A : Type*} [Ring A] (H B R X D : A) (solve : H*X-X*H = -R) :
    (H+B+R)*(1+X) - D = (1+X)*(H+B) + ((B+R)*X-X*B-D) := by
  exact eq_add_of_sub_eq' (ThreeBody.HistoryCompanion.reduce H B R X D solve)

theorem budget {b r x d k : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (small : k*(2*b+r) ≤ 1/8) (solve : x ≤ k*r) (charge : d ≤ r/8) :
    2*((b+r)*x+x*b+d) ≤ r/2 :=
  ThreeBody.HistoryCompanion.halve hb hr small solve charge

end Review.HistoryCompanion
