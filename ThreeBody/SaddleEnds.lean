module

public import ThreeBody.PowerStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-167. Mixed boundary estimates for a scalar expanding row and
arbitrarily many stable or neutral rows. The error budget for the
expanding row is cumulative, not a constant times the horizon. -/
@[expose] public noncomputable section
namespace ThreeBody.SaddleEnds
open Set Real

private theorem damped {t b M : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ M)
    (x f : ℝ → ℝ) (zero : x 0 = 0)
    (dx : ∀ s ∈ Icc 0 t, HasDerivAt x (-b*x s+f s) s)
    (small : ∀ s ∈ Icc 0 t, |f s| ≤ b*M/2) : |x t| ≤ M/2 := by
  have de (s : ℝ) : HasDerivAt (fun r => exp (b*r)) (exp (b*s)*b) s := by
    simpa using ((hasDerivAt_id' s).const_mul b).exp
  have aux := Escape.Power.growOn (f := fun s => exp (b*s)*x s)
    (g := fun s => exp (b*s)*(M/2)) (u := fun s => exp (b*s)*f s)
    ht (fun s hs => by
      apply ((de s).fun_mul (dx s hs)).congr_deriv
      ring) (fun s _ => (de s).mul_const (M/2)) (by simp [zero]) (by positivity)
    (fun s hs => by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (small s hs) (exp_pos _).le).trans_eq (by ring))
  rw [abs_mul, abs_of_pos (exp_pos _)] at aux
  exact le_of_mul_le_mul_left aux (exp_pos _)

variable {d : ℕ} {T l : ℝ}

private theorem mixed (ht : 0 ≤ T) (u f : ℝ → ℝ) (v r : ℝ → Fin d → ℝ)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (z : ∀ i, v 0 i = 0)
    (du : ∀ t ∈ Icc 0 T, HasDerivAt u (f t) t)
    (dv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => v s i) (-a i*v t i+r t i) t)
    (G g : ℝ → ℝ) (dg : ∀ t ∈ Icc 0 T, HasDerivAt G (g t) t)
    (budget : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ G t-G 0 ≤ 1/8)
    (row : ∀ t ∈ Icc 0 T, |f t| ≤ g t * max |u t| ‖v t‖)
    (rest : ∀ t ∈ Icc 0 T, ∀ i, |r t i| ≤ a i * max |u t| ‖v t‖ / 2) :
    |u 0-u T| ≤ |u T|/6 ∧ ∀ t ∈ Icc 0 T, max |u t| ‖v t‖ ≤ 4*|u T|/3 := by
  have cu : ContinuousOn u (Icc 0 T) :=
    fun t h => (du t h).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 T) :=
    continuousOn_pi.mpr fun i t h => (dv t h i).continuousAt.continuousWithinAt
  obtain ⟨s,hs,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (cu.abs.sup cv.norm)
  let M := max |u s| ‖v s‖
  have pos : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have bound (t) (h : t ∈ Icc 0 T) : max |u t| ‖v t‖ ≤ M := peak h
  have sub (t) (h : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
  have change (t) (h : t ∈ Icc 0 T) : |u t-u 0| ≤ M/8 := by
    have aux := Escape.Power.growOn h.1
      (fun i hi => (du i (sub t h hi)).sub_const (u 0))
      (fun i hi => ((dg i (sub t h hi)).sub_const (G 0)).mul_const M)
      (by simp) (by simp) (fun i hi =>
        (row i (sub t h hi)).trans (mul_le_mul_of_nonneg_left
          (bound i (sub t h hi)) (budget i (sub t h hi)).1))
    exact aux.trans ((mul_le_mul_of_nonneg_right (budget t h).2 pos).trans_eq (by ring))
  have lower : ‖v s‖ ≤ M/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact damped hs.1 pos (fun t => v t i) (fun t => r t i) (z i)
      (fun t h => dv t (sub s hs h) i) (fun t h => (rest t (sub s hs h) i).trans
        (by have := ha i; gcongr; exact bound t (sub s hs h)))
  have endpt := change T (right_mem_Icc.mpr ht)
  have top : M ≤ |u T| + M/4 := by
    rcases max_choice |u s| ‖v s‖ with h|h
    · change M = _ at h
      linarith [abs_sub_abs_le_abs_sub (u s) (u 0), change s hs,
        abs_sub_abs_le_abs_sub (u 0) (u T), abs_sub_comm (u T) (u 0)]
    · change M = _ at h
      linarith [abs_nonneg (u T)]
  rw [abs_sub_comm] at endpt
  exact ⟨by linarith,fun t h => (bound t h).trans (by linarith)⟩

/-- Apply to actual differences, without differentiating a shooting
map or postulating a lower bound for its derivative. -/
theorem secant (ht : 0 ≤ T) (hl : 0 < l)
    (x f : ℝ → ℝ) (y r : ℝ → Fin d → ℝ)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (z : ∀ i, y 0 i = 0)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (l*x t+f t) t)
    (dy : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => y s i) (-a i*y t i+r t i) t)
    (G g : ℝ → ℝ) (dg : ∀ t ∈ Icc 0 T, HasDerivAt G (g t) t)
    (budget : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ G t-G 0 ≤ 1/8)
    (row : ∀ t ∈ Icc 0 T, |f t| ≤ g t * max |x t| ‖y t‖)
    (rest : ∀ t ∈ Icc 0 T, ∀ i, |r t i| ≤ (a i+l)*max |x t| ‖y t‖ / 2) :
    |exp (l*T)*x 0-x T| ≤ |x T|/6 ∧
    ∀ t ∈ Icc 0 T, exp (l*(T-t))*max |x t| ‖y t‖ ≤ 4*|x T|/3 := by
  let w := fun t => exp (l*(T-t))
  have pos (t) : 0 < w t := exp_pos _
  have dw (t) : HasDerivAt w (-l*w t) t := by
    apply (((hasDerivAt_id' t).const_sub T).const_mul l).exp.congr_deriv
    unfold w
    ring
  have size (t) : max |w t*x t| ‖w t • y t‖ = w t*max |x t| ‖y t‖ := by
    rw [abs_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (pos t),
      mul_max_of_nonneg _ _ (pos t).le]
  have h := mixed ht (fun t => w t*x t) (fun t => w t*f t)
    (fun t => w t • y t) (fun t => w t • r t) (fun i => a i+l)
    (fun i => add_nonneg (ha i) hl.le) (fun i => by simp [z])
    (fun t h => by apply ((dw t).fun_mul (dx t h)).congr_deriv; ring)
    (fun t h i => by
      simp only [Pi.smul_apply,smul_eq_mul]
      apply ((dw t).fun_mul (dy t h i)).congr_deriv
      ring)
    G g dg budget
    (fun t h => by
      rw [size,abs_mul,abs_of_pos (pos t)]
      exact (mul_le_mul_of_nonneg_left (row t h) (pos t).le).trans_eq (by ring))
    (fun t h i => by
      rw [size,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pos t)]
      exact (mul_le_mul_of_nonneg_left (rest t h i) (pos t).le).trans_eq (by ring))
  simp only [size] at h
  simpa [w] using h

/-- A normalized launch-gap enclosure and an approximate evaluation of
the normalized map suffice for a certified terminal coordinate. -/
theorem invert {u v a b w ε : ℝ} (sec : |(a-b)-(u-v)| ≤ |u-v|/6)
    (target : |a-w| ≤ ε) (trial : |b-w| ≤ ε) : |u-v| ≤ 12*ε/5 := by
  have h := abs_sub_le a w b
  rw [abs_sub_comm w b] at h
  linarith [abs_sub_abs_le_abs_sub (u-v) (a-b),abs_sub_comm (u-v) (a-b)]

/-- With only an absolute enclosure at launch, two admissible
terminal values can be indistinguishable. -/
theorem ambiguous {u v a b ε : ℝ}
    (sec : |exp (l*T)*(a-b)-(u-v)| ≤ |u-v|/6)
    (coarse : 7*|u-v| ≤ 12*ε*exp (l*T)) :
    ∃ w : ℝ, |a-w| ≤ ε ∧ |b-w| ≤ ε := by
  have h := abs_sub_abs_le_abs_sub (exp (l*T)*(a-b)) (u-v)
  rw [abs_mul,abs_of_pos (exp_pos _)] at h
  have bd : |a-b| ≤ 2*ε := le_of_mul_le_mul_left (by linarith) (exp_pos (l*T))
  refine ⟨(a+b)/2,?_⟩
  rw [abs_le] at bd
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

/-- At an exit the reference is still in the inner quarter of the
box. Thus the negative log of the initial displacement times the
inverse saddle rate locates exit to within one fixed time constant. -/
theorem face {r u v δ S : ℝ} (hr : 0 < r) (exit : |u| = r)
    (ref : |v| ≤ r/4) (width : |exp (l*S)*δ-(u-v)| ≤ |u-v|/6) :
    δ ≠ 0 ∧ |log (r/|δ|) - l*S| ≤ log 2 := by
  have low := abs_sub_abs_le_abs_sub u v
  have high := abs_sub u v
  have p := abs_sub_abs_le_abs_sub (exp (l*S)*δ) (u-v)
  have q := abs_sub_abs_le_abs_sub (u-v) (exp (l*S)*δ)
  rw [abs_sub_comm (u-v)] at q
  rw [abs_mul,abs_of_pos (exp_pos _)] at p q
  have a : r/2 ≤ exp (l*S)*|δ| := by linarith
  have b : exp (l*S)*|δ| ≤ 2*r := by linarith
  have nz : δ ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero] at a
    linarith
  refine ⟨nz,?_⟩
  have h := log_le_log (by positivity) a
  have k := log_le_log (by positivity) b
  rw [log_div hr.ne' (by norm_num), log_mul (exp_pos _).ne' (abs_ne_zero.mpr nz),
    log_exp] at h
  rw [log_mul (exp_pos _).ne' (abs_ne_zero.mpr nz),log_exp,
    log_mul (by norm_num) hr.ne'] at k
  rw [log_div hr.ne' (abs_ne_zero.mpr nz),abs_le]
  constructor <;> linarith

/-- Recover the magnitude in the subdate formula from one log at T.
The sign is carried separately. -/
theorem subdate (l T S δ : ℝ) :
    exp (log (1+exp (l*T)*|δ|) - l*(T-S)) - exp (-(l*(T-S))) =
      exp (l*S)*|δ| := by
  rw [sub_eq_add_neg (log _) _,exp_add,exp_log (by positivity)]
  rw [show l*S = l*T + -(l*(T-S)) by ring,exp_add]
  ring

end ThreeBody.SaddleEnds
