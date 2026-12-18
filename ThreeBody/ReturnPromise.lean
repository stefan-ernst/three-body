module

public import ThreeBody.ChartPromise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! TB-98. A changing chart radius and an independently chosen normal
tube exponent. Only the true mesh starts have to lie on the carrier.
The polynomial precedes the horizon, not just the individual balls. -/
@[expose] public noncomputable section
namespace ThreeBody.Chart
open BlockArc BlockLearn

private theorem envelope (Q : Polynomial ℕ) (c l : ℕ) :
    ∃ q : Polynomial ℕ, ∀ t m N R s : ℕ, m ≤ N → N ≤ Q.eval t → R ≤ Q.eval t → s ≤ t →
      cost m (c*R) (localization l R) (N+s) ≤ q.eval t := by
  let u := Q + Polynomial.X
  let j := Q + 4*u + 3
  let b := j + Q + (3*u + 2*Q)*j
  let D := b + 4*u + 3
  let A := b + Polynomial.C c * Q * (D+1)
  let w := Polynomial.C l * (36 * (4*Q)^2 * (2*Polynomial.C l+2))
  refine ⟨w * (A+4*u+2+1) + D + A, fun t m N R s hm hN hR hs => ?_⟩
  have he : (w * (A+4*u+2+1) + D + A).eval t =
      cost (Q.eval t) (c*Q.eval t) (localization l (Q.eval t)) (Q.eval t+t) := by
    simp [w,A,D,b,j,u,cost,localization,Bits.rate,weightCost,height,degree,growth,order]
  rw [he]
  have h := hm.trans hN
  unfold cost weightCost height degree growth order localization Bits.rate
  gcongr

/-- `N` indexes the analytic radius, `n` the actual number of bits.
Extra entries of `Tubes` may simply repeat the launch and identity.
The start precision need only beat `middle N`, not `(N+1)^2`. -/
theorem return_promise (Q : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ {m d box N n R s : ℕ} {r : ℝ}
      {mesh : ℕ → Z} {flow : ℕ → Z → Z} {G : Set Z} {φ : ℕ → CZ → CZ},
      n ≤ N → 20*m+10 ≤ N → middle N ≤ s →
      N ≤ Q.eval (n+s) → R ≤ Q.eval (n+s) →
      0 < R → 1/(R:ℝ) ≤ r → 1/(2:ℝ)^m ≤ r →
      Tubes m d box N r 0 mesh flow G φ →
      Promise mesh flow n s box (q.eval (n+s)) (q.eval (n+s)) := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (Real.exp (2 * Fintype.card Coord))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,hq⟩ := envelope Q c (Fintype.card Coord)
  refine ⟨q,?_⟩
  intro m d box N n R s r mesh flow G φ hn hN hs size width hR hr hm a k hk
  have shift : 2^n ≤ (2:ℕ)^N := Nat.pow_le_pow_right (by decide) hn
  have budget := hq (n+s) m N R s (by omega) size width (by omega)
  choose p dp mp hp using fun u => common_at hm hR hr hc.le hN s
    (a.component (hk.trans shift) u)
  refine ⟨p,fun u => ⟨(dp u).trans budget,fun e =>
    (coeff_le_mass _ e).trans ((mp u).trans (pow_le_pow_right₀ (by norm_num) budget))⟩,?_⟩
  intro i hi y hy
  obtain ⟨z,hz,eq⟩ := a.track i (by omega)
  have same := sub_eq_zero.mp (norm_le_zero_iff.mp eq)
  have near : ‖scaled box y - z‖ ≤ 1/(2:ℝ)^middle N := by
    rw [← same]
    exact ((scaled_dist _ _ _).trans hy).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hs))
  have mem : scaled box y ∈ required G N := ⟨z,hz,near⟩
  have room : 3*N+m ≤ middle N := by unfold middle; omega
  have real := a.agrees k (hk.trans shift) z hz y (near.trans
    ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) room)).trans (radius_lower m d N)))
  refine (pi_norm_le_iff_of_nonneg (by unfold ulp; positivity)).mpr fun u => ?_
  have fit := hp u (scaled box y) mem
  rw [real,embed_apply,Complex.ofReal_re] at fit
  exact fit

end ThreeBody.Chart
