module

public import ThreeBody.EscapeBounds
import ThreeBody.EscapeForce
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first Chazy correction for the isosceles launch. The constants are
orbit-specific limits, not inputs to the launch-only certificate. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape
open Filter Topology Set

private theorem time_top : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id

-- If the derivative of an error allowance dominates the motion, the two
-- endpoints move inward and have the same limit.
private theorem trap {x u e v : ℝ → ℝ}
    (dx : ∀ t ≥ 0, HasDerivAt x (u t) t) (de : ∀ t ≥ 0, HasDerivAt e (v t) t)
    (h : ∀ t ≥ 0, |u t| ≤ -v t) (he : ∀ t ≥ 0, 0 ≤ e t)
    (lim : Tendsto e atTop (𝓝 0)) :
    ∃ a, Tendsto x atTop (𝓝 a) ∧ ∀ t ≥ 0, |x t - a| ≤ e t := by
  have lo := increasing (fun t ht => (dx t ht).fun_sub (de t ht))
    (fun t ht => by linarith [(abs_le.mp (h t ht)).1])
  have hi := decreasing (fun t ht => (dx t ht).fun_add (de t ht))
    (fun t ht => by linarith [(abs_le.mp (h t ht)).2])
  obtain ⟨a, _, ha⟩ := ray_limit hi (a := x 0 - e 0) (fun t ht => by
    have l : x 0 - e 0 ≤ x t - e t := lo le_rfl ht ht
    linarith [he t ht])
  have hx : Tendsto x atTop (𝓝 a) := by simpa using ha.sub lim
  have hl : Tendsto (fun t => x t - e t) atTop (𝓝 a) := by simpa using hx.sub lim
  refine ⟨a, hx, fun t ht => abs_le.mpr ?_⟩
  have u' := le_of_tendsto ha ((eventually_ge_atTop t).mono fun _ hs => hi ht (ht.trans hs) hs)
  have l' := ge_of_tendsto hl ((eventually_ge_atTop t).mono fun _ hs => lo ht (ht.trans hs) hs)
  constructor <;> linarith

-- First pass: both scaled coordinates converge at most logarithmically
-- slower than 1/t. The compact box stays away from the force singularity.
private theorem axis {x u a : ℝ → ℝ} (x0 : x 0 = 1) (u0 : u 0 ≤ 7)
    (dx : ∀ t ≥ 0, HasDerivAt x (u t) t) (du : ∀ t ≥ 0, HasDerivAt u (a t) t)
    (hu : ∀ t ≥ 0, 1 ≤ u t) (ha : ∀ t ≥ 0, -3/(1+t)^2 ≤ a t ∧ a t ≤ 0) :
    ∃ c ∈ Icc (1 : ℝ) 7, Tendsto u atTop (𝓝 c) ∧ ∀ t ≥ 0,
      x t/(1+t) ∈ Icc (1 : ℝ) 7 ∧
      |x t/(1+t) - c| ≤ 6*(1+Real.log (1+t))/(1+t) := by
  have anti := decreasing du (fun t ht => (ha t ht).2)
  obtain ⟨c, hc, lim⟩ := ray_limit anti hu
  have speed (t : ℝ) (ht : 0 ≤ t) : u t ≤ 7 := (anti le_rfl ht ht).trans u0
  have hc' := le_of_tendsto lim ((eventually_ge_atTop (0 : ℝ)).mono speed)
  have low (t : ℝ) (ht : 0 ≤ t) : c ≤ u t :=
    le_of_tendsto lim ((eventually_ge_atTop t).mono fun _ hs => anti ht (ht.trans hs) hs)
  have sh := increasing (fun t ht => shift_deriv (du t ht) 3 ht) (fun t ht => by
    have l := (ha t ht).1
    rw [neg_div] at l
    linarith)
  have ls : Tendsto (fun s => u s - 3/(1+s)) atTop (𝓝 c) := by
    simpa using lim.sub ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop time_top)
  have up (t : ℝ) (ht : 0 ≤ t) : u t ≤ c + 3/(1+t) := by
    have := ge_of_tendsto ls ((eventually_ge_atTop t).mono fun _ hs => sh ht (ht.trans hs) hs)
    linarith
  refine ⟨c, ⟨hc, hc'⟩, lim, fun t ht => ?_⟩
  have l := compare (fun s _ => line_deriv 1 c s) dx (by simp [x0]) low ht
  have r := compare dx (fun s _ => line_deriv 1 7 s) (by simp [x0]) speed ht
  have b := compare dx (fun _ hs => drift_deriv c 3 hs) (by simp [drift, x0]) up ht
  unfold drift at b
  have hp : 0 < 1+t := by positivity
  have hn := Real.log_nonneg (le_add_of_nonneg_right ht)
  refine ⟨⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
  · nlinarith
  · linarith
  · rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem rescale (μ x y : ℝ) {s : ℝ} (hs : 0 < s) :
    fx μ x y = fx μ (x/s) (y/s) / s^2 := by
  have h : leg (x/s) (y/s) = leg x y / s := by
    unfold leg
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  unfold fx
  rw [h]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

private def allowance (K t : ℝ) := K * ((2 + Real.log (1+t))/(1+t))
private def rate (K t : ℝ) := K * ((1 + Real.log (1+t))/(1+t)^2)

private theorem decay (a : ℝ) :
    Tendsto (fun t : ℝ => (a + Real.log (1+t))/(1+t)) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := a)).div_atTop time_top).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp time_top)
  simpa [add_div, Function.comp_def] using h

private theorem rate_limit (K : ℝ) : Tendsto (rate K) atTop (𝓝 0) := by
  unfold rate
  simpa [div_div, pow_two] using ((decay 1).div_atTop time_top).const_mul K

private theorem allowance_deriv (K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (allowance K) (-rate K t) t := by
  have d := (hasDerivAt_id' t).const_add 1
  apply ((((d.log (by positivity)).const_add 2).fun_div d (by positivity)).const_mul K).congr_deriv
  unfold rate
  field_simp
  ring

private theorem rate_deriv (K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (rate K) (-(K*(1+2*Real.log (1+t))/(1+t)^3)) t := by
  have d := (hasDerivAt_id' t).const_add 1
  apply ((((d.log (by positivity)).const_add 1).fun_div (d.fun_pow 2)
    (by positivity)).const_mul K).congr_deriv
  push_cast
  field_simp
  ring

namespace Flight
variable {μ : ℝ} (f : Flight μ)

private theorem expansion_data (hm : 0 < μ) (hμ : μ ≤ 1) :
    ∃ c d : ℝ, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 d) ∧
      ∀ t ≥ 0, |fx μ (f.x t) (f.y t) - fx μ c d/(1+t)^2| ≤
        48*μ*(1+2*Real.log (1+t))/(1+t)^3 := by
  have ax (t : ℝ) (ht : 0 ≤ t) :
      -3/(1+t)^2 ≤ fx μ (f.x t) (f.y t) ∧ fx μ (f.x t) (f.y t) ≤ 0 := by
    have h := f.curvature hm ht
    exact ⟨le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) h.1,
      h.2.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))⟩
  have ay (t : ℝ) (ht : 0 ≤ t) :
      -3/(1+t)^2 ≤ fy μ (f.x t) (f.y t) ∧ fy μ (f.x t) (f.y t) ≤ 0 := by
    have h := (force_bounds hm (by positivity : 0 < 1+t) (f.xb t ht).1
      (by linarith [f.yb t ht] : 1+t ≤ f.y t)).2
    exact ⟨le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) h.1, h.2⟩
  have hv (t : ℝ) (ht : 0 ≤ t) : 1 ≤ f.v t := by
    have h := velocity_bounds (b := 3) (by norm_num) f.dv ay ht
    linarith [f.v0]
  obtain ⟨c, hc, cu, bx⟩ := axis f.x0 (by linarith [f.u0]) f.dx f.du f.ub ax
  obtain ⟨d, hd, dv, by'⟩ := axis f.y0 f.v0.le f.dy f.dv hv ay
  refine ⟨c, d, cu, dv, fun t ht => ?_⟩
  have hp : 0 < 1+t := by positivity
  have hn := Real.log_nonneg (le_add_of_nonneg_right ht)
  have h := force_change hm (bx t ht).1.1 (by' t ht).1.1 hc.1 hd.1 (bx t ht).2 (by' t ht).2
  rw [rescale _ _ _ hp, div_sub_div_same, abs_div, abs_of_pos (pow_pos hp 2)]
  apply le_trans (div_le_div_of_nonneg_right h (sq_nonneg _))
  field_simp
  linarith

/-- A single logarithm plus an affine term gives *vanishing* absolute
error. This is an expression with fitted real constants: neither the
limiting velocities nor the additive offset are supplied by a query. -/
theorem log_prediction (hm : 0 < μ) (hμ : μ ≤ 1) :
    ∃ c d A : ℝ, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 d) ∧
      let err := fun t => f.base t - (A + 2*c*t - 2*fx μ c d*Real.log (1+t))
      Tendsto err atTop (𝓝 0) ∧
      ∀ t ≥ 0, |err t| ≤ 96*μ * ((2+Real.log (1+t))/(1+t)) := by
  obtain ⟨c, d, cu, dv, ha⟩ := f.expansion_data hm hμ
  let K := 48*μ
  have hk : 0 ≤ K := by unfold K; positivity
  let b := -fx μ c d
  have hn (t : ℝ) (ht : 0 ≤ t) := Real.log_nonneg (le_add_of_nonneg_right ht)
  obtain ⟨c', hc', hu⟩ := trap (fun t ht => shift_deriv (f.du t ht) b ht)
    (fun _ ht => rate_deriv K ht) (fun t ht => by
      simpa [b, K, neg_div, sub_eq_add_neg] using ha t ht)
    (fun t ht => by have := hn t ht; unfold rate; positivity) (rate_limit K)
  have eq : c' = c := tendsto_nhds_unique hc' (by
    simpa using cu.sub ((tendsto_const_nhds (x := b)).div_atTop time_top))
  subst c'
  obtain ⟨a, lim, bound⟩ := trap (fun t ht => (f.dx t ht).fun_sub (drift_deriv c b ht))
    (fun _ ht => allowance_deriv K ht) (fun t ht => by
      rw [neg_neg, show f.u t - (c + b/(1+t)) = f.u t - b/(1+t) - c by ring]
      exact hu t ht)
    (fun t ht => by have := hn t ht; unfold allowance; positivity)
    (by unfold allowance; simpa using (decay 2).const_mul K)
  have identity (t : ℝ) (ht : 0 ≤ t) :
      f.base t - (2*(1+a) + 2*c*t - 2*fx μ c d*Real.log (1+t)) =
      2*(f.x t - drift c b t - a) := by
    rw [f.base_eq ht]
    unfold b drift
    ring
  refine ⟨c, d, 2*(1+a), cu, dv, ?_, ?_⟩
  · have h := (lim.sub_const a).const_mul 2
    rw [sub_self, mul_zero] at h
    exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (identity t ht).symm)
  · intro t ht
    dsimp only
    rw [identity t ht, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      show 96*μ = 2*K by unfold K; ring, mul_assoc 2 K]
    exact mul_le_mul_of_nonneg_left (bound t ht) (by norm_num)

end Flight

/-- Advance by a factor `r` on the shifted time axis `1+t`. -/
def stretch (r t : ℝ) := r*(1+t)-1

/-- Extrapolate from three consecutive measurements on that axis. -/
def predict (r x y z : ℝ) := (r+2)*z - (2*r+1)*y + r*x

private theorem later {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) : t ≤ stretch r t := by
  unfold stretch
  nlinarith

/-- The characteristic polynomial `(X-1)²(X-r)` cancels all fitted
coefficients on a geometric grid, including the log coefficient. -/
theorem predict_exact (a b c : ℝ) {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) :
    let m := fun s => a + b*s + c*Real.log (1+s)
    let u := stretch r t
    let v := stretch r u
    predict r (m t) (m u) (m v) = m (stretch r v) := by
  have log_step (s : ℝ) (hs : 0 ≤ s) :
      Real.log (1+stretch r s) = Real.log r + Real.log (1+s) := by
    rw [show 1+stretch r s = r*(1+s) by unfold stretch; ring,
      Real.log_mul (by linarith) (by positivity)]
  have hu := ht.trans (later hr ht)
  have hv := hu.trans (later hr hu)
  dsimp only
  rw [log_step _ hv, log_step _ hu, log_step _ ht]
  unfold predict stretch
  ring

/-- A conditional jump, with absolute error `ε` allowed in each of the
three inputs. No fitted velocities or offset are used by `predict`. -/
theorem Flight.jump {μ r t : ℝ} (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1)
    (hr : 1 ≤ r) (ht : 0 ≤ t) {x y z ε : ℝ}
    (hx : |x - f.base t| ≤ ε) (hy : |y - f.base (stretch r t)| ≤ ε)
    (hz : |z - f.base (stretch r (stretch r t))| ≤ ε) :
    |predict r x y z - f.base (stretch r (stretch r (stretch r t)))| ≤
      (4*r+4)*(96*μ*((2+Real.log (1+t))/(1+t))) + (4*r+3)*ε := by
  obtain ⟨c,d,A,_,_,_,bound⟩ := f.log_prediction hm hμ
  let m (s : ℝ) := A + 2*c*s + (-(2*fx μ c d))*Real.log (1+s)
  let E := allowance (96*μ) t
  have mono := decreasing (fun _ hs => allowance_deriv (96*μ) hs) (fun s hs => by
    have := Real.log_nonneg (le_add_of_nonneg_right hs)
    unfold rate
    exact neg_nonpos.mpr (by positivity))
  have err (s : ℝ) (hs : t ≤ s) : |f.base s - m s| ≤ E := by
    have h := bound s (ht.trans hs)
    simp only [m, neg_mul, ← sub_eq_add_neg] at h ⊢
    exact h.trans (mono ht (ht.trans hs) hs)
  let u := stretch r t
  let v := stretch r u
  let w := stretch r v
  have hu : t ≤ u := later hr ht
  have hv : t ≤ v := hu.trans (later hr (ht.trans hu))
  have hw : t ≤ w := hv.trans (later hr (ht.trans hv))
  have h0 : predict r (m t) (m u) (m v) = m w :=
    predict_exact A (2*c) (-(2*fx μ c d)) hr ht
  have ex := (abs_sub_le x (f.base t) (m t)).trans (add_le_add hx (err t le_rfl))
  have ey := (abs_sub_le y (f.base u) (m u)).trans (add_le_add hy (err u hu))
  have ez := (abs_sub_le z (f.base v) (m v)).trans (add_le_add hz (err v hv))
  have weighted (a b k : ℝ) (h : |a-b| ≤ ε+E) (hk : 0 ≤ k) :
      - (k*(ε+E)) ≤ k*(a-b) ∧ k*(a-b) ≤ k*(ε+E) := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left h hk
  have h1 := weighted _ _ r ex (by linarith)
  have h2 := weighted _ _ (2*r+1) ey (by linarith)
  have h3 := weighted _ _ (r+2) ez (by linarith)
  have h4 := abs_le.mp (err w hw)
  change |predict r x y z - f.base w| ≤ (4*r+4)*E + (4*r+3)*ε
  unfold predict at h0 ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h0, h1, h2, h3, h4]

end ThreeBody.Escape
