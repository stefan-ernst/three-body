module

public import ThreeBody.ChartPromise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-74. Use the same complex flow tube as in (P) to control the
long-flow Lipschitz constant on the learner's enlarged zones. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open BlockLearn BlockArc Metric

variable {m d box n s : ℕ} {r ρ : ℝ} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {G : Set Z} {φ : ℕ → CZ → CZ}

theorem Tubes.center (a : Tubes m d box n r ρ mesh flow G φ) (hr : 0 ≤ r)
    {k : ℕ} (hk : k ≤ 2^n) {z : Z} (hz : z ∈ G) :
    AnalyticOnNhd ℂ (φ k) (closedBall (embed z) (radius m d n)) ∧
    ∀ u ∈ closedBall (embed z) (radius m d n), ‖φ k u‖ ≤ 2^m := by
  obtain ⟨P,_,_,fix,_,h⟩ := a.charts z hz
  have mem := mem_closedBall_self (x := embed z) (by positivity : 0 ≤ 2*r)
  simpa only [fix z hz mem] using h k hk _ mem

theorem Tubes.inner (a : Tubes m d box n r ρ mesh flow G φ)
    (hρ : ρ ≤ clearance m d n) (hd : d ≤ m)
    (hn : 20*m+10 ≤ n) (hs : (n+1)^2 ≤ s) {i : ℕ} (hi : i ≤ 2^n) :
    ∃ z ∈ G, ∀ x, ‖x-mesh i‖ ≤ ulp s →
      embed (scaled box x) ∈ closedBall (embed z) (radius m d n / 4) := by
  obtain ⟨z,hz,h⟩ := a.track i hi
  refine ⟨z,hz,fun x hx => ?_⟩
  rw [mem_closedBall_iff_norm, ← embed_sub, norm_embed]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (scaled box (mesh i)) _).trans
  apply ((add_le_add ((scaled_dist _ _ _).trans hx) (h.trans hρ)).trans (start_room hd hn hs)).trans
  apply le_trans _ (div_le_div_of_nonneg_right (radius_lower m d n) (by norm_num : (0:ℝ) ≤ 4))
  rw [div_div, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold middle; omega))

theorem Tubes.complex_lip (a : Tubes m d box n r ρ mesh flow G φ)
    (hr : 0 ≤ r) {k : ℕ} (hk : k ≤ 2^n) {z : Z} (hz : z ∈ G)
    {x y : CZ} (hx : x ∈ closedBall (embed z) (radius m d n / 2))
    (hy : y ∈ closedBall (embed z) (radius m d n / 2)) :
    ‖φ k x - φ k y‖ ≤ 2^(3*n+2*m+1) * ‖x-y‖ := by
  obtain ⟨hol,bd⟩ := a.center hr hk hz
  have pos := radius_pos m d n
  have sub : closedBall (embed z) (radius m d n / 2) ⊆ closedBall (embed z) (radius m d n) :=
    closedBall_subset_closedBall (by linarith)
  have der (u : CZ) (hu : u ∈ closedBall (embed z) (radius m d n / 2)) :
      ‖fderiv ℂ (φ k) u‖ ≤ 2^(3*n+2*m+1) := by
    have incl : closedBall u (radius m d n / 2) ⊆ closedBall (embed z) (radius m d n) :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hu])
    rw [← norm_iteratedFDeriv_one]
    apply (derivative_bound (by positivity : 0 ≤ (2:ℝ)^m)
      (by positivity : 0 < radius m d n / 2) 1 (by simp : (1:ℕ) * (radius m d n / 2) ≤
        radius m d n / 2) (hol.mono incl) (fun w hw => bd w (incl hw))).trans
    rw [pow_one, ← div_eq_mul_inv]
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right (radius_lower m d n) (by norm_num : (0:ℝ) ≤ 2))).trans
    rw [div_div, div_div_eq_mul_div, div_one, ← mul_assoc, ← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (convex_closedBall (embed z) (radius m d n / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hol u (sub hu)).differentiableAt) der hy hx

theorem Tubes.flow_lip (a : Tubes m d box n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m d n) (hd : d ≤ m)
    (hn : 20*m+10 ≤ n) (hs : (n+1)^2 ≤ s) {i k : ℕ} (hi : i+k ≤ 2^n)
    {x y : Z} (hx : ‖x-mesh i‖ ≤ ulp s) (hy : ‖y-mesh i‖ ≤ ulp s) :
    ‖flow k x - flow k y‖ ≤ 2^(3*n+2*m+1) * ‖x-y‖ := by
  obtain ⟨z,hz,inside⟩ := a.inner hρ hd hn hs (i := i) (by omega)
  have sub : closedBall (embed z) (radius m d n / 4) ⊆ closedBall (embed z) (radius m d n / 2) :=
    closedBall_subset_closedBall (by linarith [radius_pos m d n])
  have lip := a.complex_lip hr (k := k) (by omega) hz (sub (inside x hx)) (sub (inside y hy))
  rw [(a.ball hρ hd hn hs hi hx).2, (a.ball hρ hd hn hs hi hy).2,
    ← embed_sub, norm_embed, ← embed_sub, norm_embed] at lip
  exact lip.trans (mul_le_mul_of_nonneg_left (scaled_dist _ _ _) (by positivity))

end ThreeBody.Chart
