import ThreeBody.HistoryFold
import ThreeBody.MirrorTide

namespace Review.HistoryFold

theorem residual {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (L Z W : ℝ → R) (s : ℝ) (A B D : R)
    (left : HasDerivAt L (-(L s * A)) s)
    (fit : HasDerivAt Z (A * Z s + Z s * B + D) s)
    (right : HasDerivAt W (-(B * W s)) s) :
    HasDerivAt (fun t => L t * Z t * W t) (L s * D * W s) s :=
  ThreeBody.HistoryFold.sandwich L Z W s A B D left fit right

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem commonStart (x a y z w : V) (C δ e : ℝ) (he : 0 ≤ e)
    (restart : ‖y-a‖ ≤ δ)
    (samePanel : ‖x-y‖ ≤ C * (‖z-w‖ + δ + e)) :
    ‖x-a‖ ≤ (C+1) * (‖z-w‖ + δ + e) :=
  ThreeBody.HistoryFold.restart x a y z w he restart samePanel

theorem replaceStep (P : V →L[ℝ] V →L[ℝ] ℝ) (F W : V →L[ℝ] V) (x : V) :
    |P (F x) (F x) - P (W x) (W x)| ≤
      ‖P‖ * (‖F‖ + ‖W‖) * ‖F-W‖ * ‖x‖^2 :=
  ThreeBody.HistoryFold.bridge P F W x

-- The trajectory may begin at any panel. The defect allowances need
-- not be equal and there is no bound on the number of panels.
theorem boundaries (n : ℕ) (P : ℕ → V →L[ℝ] V →L[ℝ] ℝ) (x : ℕ → V)
    (δ : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (pos : ∀ i ≤ n, c * ‖x i‖ ^ 2 ≤ P i (x i) (x i))
    (nn : ∀ i < n, 0 ≤ δ i)
    (step : ∀ i < n, P (i+1) (x (i+1)) (x (i+1)) - P i (x i) (x i) ≤ δ i * ‖x i‖ ^ 2)
    (budget : ∑ i ∈ Finset.range n, δ i ≤ c/2) :
    ∀ i ≤ n, c * ‖x i‖ ^ 2 ≤ 2 * P 0 (x 0) (x 0) :=
  ThreeBody.HistoryFold.sampled n (fun i => P i (x i) (x i)) (fun i => ‖x i‖)
    δ hc pos nn step budget

theorem tidalSum {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (n : ℝ)/4 * (a+b)^2 ≤ ∑ i, ∑ j,
      (a * (3*u i*u j - if i = j then 1 else 0) +
       b * (3*v i*v j - if i = j then 1 else 0))^2 :=
  ThreeBody.MirrorTide.pair hn u v hu hv a b ha hb

theorem massLoss (h heavy weak strong total : ℝ)
    (middle : heavy / 2 ≤ h + h)
    (triangle : weak ≤ 8 * heavy)
    (light : strong / 2 ≤ h + 2 * weak)
    (sum : total ≤ 2 * (heavy + weak + strong)) : total ≤ 332 * h :=
  ThreeBody.MirrorTide.massBudget h heavy weak strong total middle triangle light sum

theorem weighted (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) :=
  ThreeBody.MirrorTide.speeds a b x y ha hb

open Set

theorem escapeSpeed (f τ : ℝ → ℝ) (a b V ε : ℝ) (hab : a ≤ b)
    (hv : 0 ≤ V) (clock : τ b - τ a ≤ ε)
    (rate : ∀ t ∈ Icc a b, ∃ u w, HasDerivAt f u t ∧ HasDerivAt τ w t ∧
      0 ≤ w ∧ |u| ≤ V/2*w)
    (anchor : ∃ s ∈ Icc a b, f s ≤ 2*V*ε) :
    ∀ t ∈ Icc a b, f t ≤ 5/2*V*ε :=
  ThreeBody.MirrorTide.escape f τ hab hv clock rate anchor

theorem projectedFlight (x : ℝ → ℝ) (a b V R : ℝ) (hab : a ≤ b)
    (rate : ∀ t ∈ Icc a b, ∃ u, HasDerivAt x u t ∧ |u-V| ≤ V/2)
    (width : x b - x a ≤ R) : V * (b-a) ≤ 2*R :=
  ThreeBody.MirrorTide.band x hab rate width

end Review.HistoryFold
