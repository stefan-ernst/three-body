import ThreeBody.HistoryMetric

namespace Review.HistoryMetric

theorem missing {E F X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (S : Set E) (A : Set X) (R : X → E → F) (fit : X → E)
    (x : X) (u : E) (d K e τ : ℝ)
    (allowed : x ∈ A) (hk : 0 ≤ K) (defect : ‖R x u‖ ≤ e)
    (direct : ∀ v ∈ S, ‖R x v - R x u‖ ≤ K * ‖v-u‖)
    (best : ∀ a ∈ A, ∀ v ∈ S, ‖R a (fit a)‖ ≤ ‖R a v‖)
    (miss : ∀ a ∈ A, τ < ‖R a (fit a)‖)
    (margin : K*d + e ≤ τ) : ∀ v ∈ S, d < ‖v-u‖ :=
  ThreeBody.HistoryMetric.freeStart S A R fit x u allowed hk defect direct best miss margin

theorem perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E →L[ℝ] ℝ) (A B : E →L[ℝ] E) (u v : E) :
    |P (B u) v + P u (B v) - (P (A u) v + P u (A v))| ≤
      2 * ‖P‖ * ‖B-A‖ * ‖u‖ * ‖v‖ :=
  ThreeBody.HistoryMetric.changeGenerator P A B u v

theorem noExit (E : ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) (D c r : ℝ)
    (ord : ∀ i < n, t i ≤ t (i+1))
    (cont : ∀ i < n, ContinuousOn E (Set.Icc (t i) (t (i+1))))
    (rate : ∀ i < n, ∀ x ∈ Set.Ioo (t i) (t (i+1)),
      ∃ d, HasDerivAt E d x ∧ d ≤ D)
    (budget : E (t 0) + D*(t n - t 0) < c*r^2)
    (exit : c*r^2 ≤ E (t n)) : False :=
  (ThreeBody.HistoryMetric.excludeExit E t n D (c*r^2) ord cont rate budget).not_ge exit

theorem loss {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ua : a ≤ 1) (ub : b ≤ 1) (prod : 1 - δ ≤ a*b) :
    1 - δ ≤ a ∧ 1 - δ ≤ b :=
  ThreeBody.HistoryMetric.leak ha hb ua ub prod

theorem switch (a d : ℝ) :
    (a+d)/2 ≤ |a-d| ∨ (a+d)/2 ≤ |4*a-d/4| :=
  ThreeBody.HistoryMetric.contrast a d

theorem rotation (a b d c s : ℝ) :
    (a*c^2 - 2*b*c*s + d*s^2) - (a*s^2 + 2*b*c*s + d*c^2) =
      (a-d)*(c^2-s^2) - 2*b*(2*c*s) ∧
    2*((a-d)*c*s + b*(c^2-s^2)) = (a-d)*(2*c*s) + 2*b*(c^2-s^2) :=
  ThreeBody.HistoryMetric.doubleAngle a b d c s

end Review.HistoryMetric
