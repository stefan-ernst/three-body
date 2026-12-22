module
public import ThreeBody.CommonClock
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-236. A restoring sign at radial opposition and the cost of
composing a periodic leading return with slow parameter leakage. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnSwing
open Filter Set MeasureTheory Topology

private theorem mechanical {x p : ℝ → V3} {t : ℝ} {v a : V3}
    (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) t)
    (hp : ∀ k, HasDerivAt (fun s => p s k) (a k) t)
    (r : 0 < length3 (x t)) :
    HasDerivAt (fun s => dot (p s) (p s)/2 - (length3 (x s))⁻¹)
      (dot (p t) a + dot (x t) v / length3 (x t)^3) t := by
  have sym (u w : V3) : dot u w = dot w u :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have dx := dot_deriv (p := x) (q := x) hx hx
  have dp := dot_deriv (p := p) (q := p) hp hp
  have dr := dx.sqrt (Real.sqrt_pos.mp r).ne'
  apply ((dp.div_const 2).fun_sub (dr.fun_inv r.ne')).congr_deriv
  rw [sym a (p t), sym v (x t)]
  unfold length3 at *
  field_simp
  ring

/-- The actual power in one Kepler energy is minus the mass ratio
times the derivative of the interaction along that planet's Kepler
flow, with the other planet held fixed. Includes the indirect term. -/
theorem exchange {q p X V : ℝ → V3} {t μ : ℝ} (z u : V3)
    (star : 0 < length3 (q t)) (apart : 0 < length3 (q t-z))
    (dx : ∀ k, HasDerivAt (fun s => q s k) (p t k + μ*(p t k+u k)) t)
    (dp : ∀ k, HasDerivAt (fun s => p s k)
      (-q t k / length3 (q t)^3 + μ*(z k-q t k)/length3 (q t-z)^3) t)
    (sameX : X t = q t) (sameV : V t = p t)
    (dX : ∀ k, HasDerivAt (fun s => X s k) (p t k) t)
    (dV : ∀ k, HasDerivAt (fun s => V s k) (-q t k / length3 (q t)^3) t) :
    ∃ a : ℝ, HasDerivAt (fun s => dot (p s) (p s)/2 - (length3 (q s))⁻¹) (-μ*a) t ∧
      HasDerivAt (fun s => dot (V s+u) (V s+u)/2 - (length3 (X s-z))⁻¹) a t := by
  have h := mechanical (x := fun s => X s-z) (p := fun s => V s+u)
    (v := p t) (a := fun k => -q t k / length3 (q t)^3)
    (fun k => (dX k).sub_const (z k)) (fun k => (dV k).add_const (u k))
    (by simpa [sameX] using apart)
  refine ⟨_, ?_, h⟩
  apply (mechanical (x := q) (p := p)
    (v := fun k => p t k + μ*(p t k+u k))
    (a := fun k => -q t k / length3 (q t)^3 + μ*(z k-q t k)/length3 (q t-z)^3)
    dx dp star).congr_deriv
  rw [sameX, sameV]
  simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
  ring

/-- `R` is squared radius, `u` is half its derivative. This avoids
ever dividing by a radius at the degenerate pericenter. -/
def force (R u : ℝ → ℝ) (T ψ : ℝ) :=
  ∫ t in (0:ℝ)..T, u t / (Real.sqrt (R t + R (t-ψ)))^3

theorem curvature {R u : ℝ → ℝ} {T ψ c : ℝ} {S : Set ℝ}
    (ht : 0 < T) (hc : 0 < c) (hs : S ∈ 𝓝 ψ)
    (dr : ∀ t, HasDerivAt R (2*u t) t) (hu : Continuous u)
    (bound : ∀ t, |u t| ≤ 1)
    (gap : ∀ x ∈ S, ∀ t, c ≤ Real.sqrt (R t + R (t-x)))
    (opposite : ∀ t ∈ Ioc 0 T, u t * u (t-ψ) ≤ 0)
    (strict : ∃ t ∈ Icc 0 T, u t * u (t-ψ) < 0) :
    ∃ a < 0, HasDerivAt (force R u T) a ψ := by
  let d := fun x t => Real.sqrt (R t + R (t-x))
  let F := fun x t => u t / d x t ^ 3
  let G := fun x t => 3*(u t * u (t-x)) / d x t ^ 5
  have pos (x) (hx : x ∈ S) (t) : 0 < d x t := hc.trans_le (gap x hx t)
  have hr : Continuous R := continuous_iff_continuousAt.mpr fun t => (dr t).continuousAt
  have cd (x) : Continuous (d x) :=
    (hr.add (hr.comp (continuous_id.sub continuous_const))).sqrt
  have cf (x) (hx : x ∈ S) : Continuous (F x) :=
    hu.div ((cd x).pow 3) fun t => pow_ne_zero _ (pos x hx t).ne'
  have hψ := mem_of_mem_nhds hs
  have cg : Continuous (G ψ) :=
    (continuous_const.mul (hu.mul (hu.comp (continuous_id.sub continuous_const)))).div
      ((cd ψ).pow 5) fun t => pow_ne_zero _ (pos ψ hψ t).ne'
  have deriv (x) (hx : x ∈ S) (t) : HasDerivAt (fun y => F y t) (G x t) x := by
    have h := pos x hx t
    have hq := (dr (t-x)).comp x ((hasDerivAt_id' x).const_sub t)
    have hd := (hq.const_add (R t)).sqrt (Real.sqrt_pos.mp h).ne'
    apply ((hasDerivAt_const x (u t)).fun_div (hd.fun_pow 3)
      (pow_ne_zero _ h.ne')).congr_deriv
    simp only [Function.comp_apply, G, d]
    unfold d at h
    field_simp
    ring
  have maj (x) (hx : x ∈ S) (t) : ‖G x t‖ ≤ 3 / c^5 := by
    unfold G
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (pow_pos (pos x hx t) 5)]
    exact div_le_div₀ (by norm_num) (by
      simpa using mul_le_mul_of_nonneg_left
        (mul_le_mul (bound t) (bound (t-x)) (abs_nonneg _) (by norm_num)) (by norm_num : (0:ℝ) ≤ 3))
      (by positivity) (pow_le_pow_left₀ hc.le (gap x hx t) 5)
  have df := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (a := 0) (b := T) (μ := volume) (bound := fun _ => 3/c^5) hs
    (eventually_of_mem hs fun x hx => (cf x hx).aestronglyMeasurable)
    ((cf ψ hψ).intervalIntegrable _ _) cg.aestronglyMeasurable
    (Eventually.of_forall fun t _ x hx => maj x hx t) intervalIntegrable_const
    (Eventually.of_forall fun t _ x hx => deriv x hx t)
  refine ⟨_, ?_, df.2⟩
  have le (t) (ht' : t ∈ Ioc 0 T) : G ψ t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (opposite t ht')) (pow_pos (pos ψ hψ t) _).le
  obtain ⟨t,mem,lt⟩ := strict
  have neg : G ψ t < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) lt) (pow_pos (pos ψ hψ t) _)
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => (0:ℝ)) ht cg.continuousOn continuousOn_const le ⟨t,mem,neg⟩

/-- Fixed common-clock duration: the unmeasured physical duration
cancels from the mean difference. The eccentric sum sees only energy sum. -/
theorem phases {P a b dt dl₁ dl₂ du₁ du₂ : ℝ}
    (l₁ : dl₁ = dt-3*P*a) (l₂ : dl₂ = dt-3*P*b)
    (clock : (du₁+P*a+du₂+P*b)/2 + P*(a+b)/2 = 0) :
    dl₁-dl₂ = -3*P*(a-b) ∧ (du₁+du₂)/2 = -P*(a+b) := by
  constructor <;> linarith

/-- Energy of the leading exchange, with `P` the fast period and
`B` the interaction integral, not its time average. -/
theorem invariant {B ψ D : ℝ → ℝ} {t P f : ℝ}
    (hB : HasDerivAt B f (ψ t)) (hψ : HasDerivAt ψ (-3*P*D t) t)
    (hD : HasDerivAt D (-2*f) t) :
    HasDerivAt (fun s => 3*P/4 * D s^2 - B (ψ s)) 0 t := by
  apply (((hD.fun_pow 2).const_mul (3*P/4)).fun_sub (hB.comp t hψ)).congr_deriv
  ring

/-- Bounds on action distance and lifted phase error relative to
the frozen real translation. No growth factor per oscillation. -/
theorem shear (A Q : ℕ → ℝ) (n : ℕ) {ε L C : ℝ}
    (he : 0 ≤ ε) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (slow : ∀ i < n, A (i+1) ≤ A i + C*ε^2)
    (fast : ∀ i < n, Q (i+1) ≤ Q i + ε*L*A i + C*ε^2) :
    A n ≤ A 0 + n*C*ε^2 ∧
    Q n ≤ Q 0 + n*ε*L*A 0 + n*C*ε^2 + (n:ℝ)^2/2*L*C*ε^3 := by
  obtain ⟨a,q⟩ := CommonClock.cycles A Q n (mul_nonneg he hl) slow fast
  constructor
  · linarith
  · linarith [show 0 ≤ (n:ℝ)*L*C*ε^3 by positivity]

end ThreeBody.ReturnSwing
