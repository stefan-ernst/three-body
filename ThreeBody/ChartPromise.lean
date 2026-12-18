module

public import ThreeBody.ChartCommon
public import ThreeBody.BlockPromise
import Mathlib.Tactic.Positivity

/-! TB-68. Derive the constructor's exact R16 promise from fixed-width
phase retractions, a bounded shrinking complex flow tube, and tracking.
No polynomial or phase data are passed to the constructor. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open BlockArc BlockLearn Metric

abbrev CZ := Coord → ℂ

/-- One launch and one horizon. `G` and all chart arguments use input
coordinates divided by `2^box`; the complex flow returns *unscaled*
outputs. A total function outside the tube can be filled arbitrarily.
The hypotheses concern every duration `k` through the horizon. -/
structure Tubes (m d box n : ℕ) (r ρ : ℝ) (mesh : ℕ → Z) (flow : ℕ → Z → Z)
    (G : Set Z) (φ : ℕ → CZ → CZ) : Prop where
  inside : ∀ z ∈ G, ‖z‖ ≤ 1/2
  track : ∀ i ≤ 2^n, ∃ z ∈ G, ‖scaled box (mesh i) - z‖ ≤ ρ
  agrees : ∀ k ≤ 2^n, ∀ z ∈ G, ∀ y, ‖scaled box y - z‖ ≤ radius m d n →
    φ k (embed (scaled box y)) = embed (flow k y)
  charts : ∀ z ∈ G, ∃ P : CZ → CZ,
    let B := closedBall (embed z) (2*r)
    AnalyticOnNhd ℂ P B ∧
    (∀ u ∈ B, ‖u-P u‖ ≤ 2^m) ∧
    (∀ w ∈ G, embed w ∈ B → P (embed w) = embed w) ∧
    (∀ u ∈ B, ∀ v ∈ B, ‖P u - P v‖ ≤ 2^m * ‖u-v‖) ∧
    ∀ k ≤ 2^n, ∀ u ∈ B,
      AnalyticOnNhd ℂ (φ k) (closedBall (P u) (radius m d n)) ∧
      ∀ v ∈ closedBall (P u) (radius m d n), ‖φ k v‖ ≤ 2^m

variable {m d box n s : ℕ} {r ρ : ℝ} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {G : Set Z} {φ : ℕ → CZ → CZ}

theorem Tubes.component (a : Tubes m d box n r ρ mesh flow G φ)
    {k : ℕ} (hk : k ≤ 2^n) (i : Coord) :
    Atlas m d n r G (fun x => φ k x i) := by
  refine ⟨a.inside,?_⟩
  intro z hz
  obtain ⟨P,hp,disp,fix,lip,h⟩ := a.charts z hz
  refine ⟨P,hp,disp,fix,lip,?_,?_⟩
  · intro u hu v hv
    let π : CZ →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (π.analyticAt _).comp ((h k hk u hu).1 v hv)
  · intro u hu v hv
    exact (norm_le_pi_norm _ i).trans ((h k hk u hu).2 v hv)

theorem scaled_dist (box : ℕ) (x y : Z) : ‖scaled box x - scaled box y‖ ≤ ‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  apply le_trans _ (norm_le_pi_norm (x-y) i)
  simp only [scaled, Pi.sub_apply, ← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^box)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))

/-- Transfer every ball, not just the exact mesh points. -/
theorem Tubes.ball (a : Tubes m d box n r ρ mesh flow G φ)
    (hρ : ρ ≤ clearance m d n) (hd : d ≤ m)
    (hn : 20*m+10 ≤ n) (hs : (n+1)^2 ≤ s) {i k : ℕ} (hi : i+k ≤ 2^n)
    {y : Z} (hy : ‖y-mesh i‖ ≤ ulp s) :
    scaled box y ∈ required G n ∧ φ k (embed (scaled box y)) = embed (flow k y) := by
  obtain ⟨z,hz,close⟩ := a.track i (by omega)
  have near : ‖scaled box y - z‖ ≤ 1/2^middle n :=
    (norm_sub_le_norm_sub_add_norm_sub _ (scaled box (mesh i)) _).trans
      ((add_le_add ((scaled_dist _ _ _).trans hy) (close.trans hρ)).trans (start_room hd hn hs))
  refine ⟨⟨z,hz,near⟩,a.agrees k (by omega) z hz y (near.trans ?_)⟩
  apply le_trans _ (radius_lower m d n)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold middle; omega))

/-- Recover the box premise for the constructor at every point of the
ball. This includes starts obtained by rounding a reciprocal length. -/
theorem Tubes.box_bound (a : Tubes m d box n r ρ mesh flow G φ)
    (hρ : ρ ≤ clearance m d n) (hd : d ≤ m) (hn : 20*m+10 ≤ n)
    (hs : (n+1)^2 ≤ s) {i : ℕ} (hi : i ≤ 2^n)
    {y : Z} (hy : ‖y-mesh i‖ ≤ ulp s) (j : Coord) : |y j| ≤ 2^box := by
  obtain ⟨z,hz,close⟩ := (a.ball hρ hd hn hs (k := 0) hi hy).1
  have small : 1/(2:ℝ)^middle n ≤ 1/2 := by
    simpa using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^1)
      (pow_le_pow_right₀ (by norm_num) (show 1 ≤ middle n by unfold middle; omega))
  have bd : ‖scaled box y‖ ≤ 1 := by
    linarith [norm_le_norm_sub_add (scaled box y) z, a.inside z hz]
  have h := (norm_le_pi_norm _ j).trans bd
  simpa only [scaled, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^box),
    div_le_one (by positivity : (0:ℝ) < 2^box)] using h

/-- Consume the shared promise with TB-70's actual rational row map.
The box check follows from tracking, with no extra premise on the row. -/
theorem Tubes.fit (a : Tubes m d box n r ρ mesh flow G φ)
    (hρ : ρ ≤ clearance m d n) (hd : d ≤ m) (hn : 20*m+10 ≤ n)
    (hs : (n+1)^2 ≤ s) {D A : ℕ} (h : Promise mesh flow n s box D A)
    {k : ℕ} (hk : k ≤ 2^n) (u : Coord) :
    ∃ f : (Fin (width D) → ℝ) →ₗ[ℝ] ℝ, (∀ j, |f (Pi.single j 1)| ≤ 2^A) ∧
      ∀ i, i+k ≤ 2^n → ∀ x, ‖lift x - mesh i‖ ≤ ulp s →
        |f (realRow (unitRow (features box D x))) - flow k (lift x) u| ≤ ulp (4*s) := by
  obtain ⟨f,b,fit⟩ := h.fit hk u
  exact ⟨f,b,fun i hi x hx => fit i hi x hx (a.box_bound hρ hd hn hs (by omega) hx)⟩

/-- R16 (P), with one quadratic natural polynomial for degree and log
height. Both uniform bounds are chosen *before* the launch, its complex
extension and its reference graph. -/
theorem promise (m d box : ℕ) (hd : d ≤ m) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧
      ∀ n ≥ 20*m+10, ∀ s ≥ (n+1)^2,
      ∀ ρ ≤ clearance m d n, ∀ (mesh : ℕ → Z) (flow : ℕ → Z → Z) (G : Set Z) (φ : ℕ → CZ → CZ),
        Tubes m d box n r ρ mesh flow G φ →
        Promise mesh flow n s box (q.eval (n+s)) (q.eval (n+s)) := by
  obtain ⟨q,dq,hq⟩ := common (ι := Coord) m d hr
  refine ⟨q,dq,?_⟩
  intro n hn s hs ρ hρ mesh flow G φ a k hk
  choose p dp mp hp using fun u => hq n s hn G _ (a.component hk u)
  refine ⟨p,fun u => ⟨dp u,fun e => (coeff_le_mass _ e).trans (mp u)⟩,?_⟩
  intro i hi y hy
  obtain ⟨inside,real⟩ := a.ball hρ hd hn hs hi hy
  refine (pi_norm_le_iff_of_nonneg (by unfold ulp; positivity)).mpr fun u => ?_
  have fit := hp u (scaled box y) inside
  rw [real, embed_apply, Complex.ofReal_re] at fit
  exact fit

/-- Physical-time specialization. The choice of time sign belongs to
`z` and `Φ`; `Φ` is the lifted flow, with time argument first. -/
def sample {α : Type} (d : ℕ) (f : ℝ → α) (i : ℕ) : α :=
  f (i * (1/2^d))

theorem physical (m d box : ℕ) (hd : d ≤ m) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧
      ∀ n ≥ 20*m+10, ∀ s ≥ (n+1)^2,
      ∀ (z : ℝ → Z) (Φ : ℝ → Z → Z) (G : Set Z) (φ : ℕ → CZ → CZ),
        Tubes m d box n r (tracking m d n) (sample d z) (sample d Φ) G φ →
        ∀ k : ℕ, k ≤ 2^n → ∃ P : Coord → Polynomial21,
          (∀ u, (P u).totalDegree ≤ q.eval (n+s) ∧
            ∀ e, |(P u).coeff e| ≤ 2^q.eval (n+s)) ∧
          ∀ i : ℕ, i+k ≤ 2^n → ∀ y, ‖y - z (i * (1/2^d))‖ ≤ 1/2^s →
            ‖(fun u => MvPolynomial.eval (scaled box y) (P u)) - Φ (k * (1/2^d)) y‖ ≤
              1/2^(4*s) := by
  obtain ⟨q,dq,hq⟩ := promise m d box hd hr
  exact ⟨q,dq,fun n hn s hs z Φ G φ => hq n hn s hs _ (tracking_le (by omega))
    (sample d z) (sample d Φ) G φ⟩

/-- R16c specialization for TB-73. The same polynomial budget covers all
input depths and every sufficiently large dyadic subhorizon. -/
theorem mesh_promise (m d box : ℕ) (hd : d ≤ m) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧
      ∀ B n : ℕ, 20*m+10 ≤ n → n ≤ d+B/5 → ∀ s ≥ (n+1)^2,
      ∀ (z : ℝ → Z) (Φ : ℝ → Z → Z) (G : Set Z) (φ : ℕ → CZ → CZ),
        Tubes m d box n r (2^m * horizon d n / 2^B) (sample d z) (sample d Φ) G φ →
        Promise (sample d z) (sample d Φ) n s box (q.eval (n+s)) (q.eval (n+s)) := by
  obtain ⟨q,dq,hq⟩ := promise m d box hd hr
  exact ⟨q,dq,fun B n hn hB s hs z Φ G φ =>
    hq n hn s hs _ (mesh_le hB) (sample d z) (sample d Φ) G φ⟩

end ThreeBody.Chart
