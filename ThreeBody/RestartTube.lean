module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-56 / R12–13. Two-sided bounds for the projected Fourier
problem versus forward propagation of a restartable set. -/
@[expose] public section
noncomputable section
namespace ThreeBody.RestartTube
open Filter Topology

/-- The projection kills the tangent component of the variation *and*
its dynamics. The forcing in the quotient only sees the other errors. -/
theorem projected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → E →L[ℝ] E} {u l : ℝ → E} {A B : E →L[ℝ] E} {b : E} {t : ℝ}
    (dp : HasDerivAt P B t) (du : HasDerivAt u (A (u t) + b) t)
    (dl : HasDerivAt l (A (l t)) t) (kill : ∀ s, P s (l s) = 0) :
    HasDerivAt (fun s => P s (u s))
      ((B + P t * A) (u t - l t) + P t b) t := by
  have h := dp.clm_apply dl
  simp only [kill] at h
  have z := h.unique (hasDerivAt_const t (0 : E))
  convert dp.clm_apply du using 1
  simp only [add_apply, mul_apply_eq_comp, map_sub, map_add]
  rw [← sub_eq_zero]
  convert congrArg Neg.neg z using 1 <;> abel

/-- Iterate a contraction from the left for stable errors and from
the right for unstable errors. `a` is a bound for the forced response. -/
theorem inward (x : ℕ → ℝ) {a r M : ℝ} (hr : 0 ≤ r) (start : x 0 ≤ a + M)
    (step : ∀ j, x (j+1) ≤ r*x j + (1-r)*a) (n : ℕ) :
    x n ≤ a + r^n*M := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    linarith [step n, mul_le_mul_of_nonneg_left ih hr]

/-- For a fixed good search index `k`, the finitely many earlier
branches that ever fail have all failed by some common stage. This
does not compute the stage or certify a particular finite prefix. -/
theorem stabilization (pass : ℕ → ℕ → Prop)
    (nested : ∀ i m n, m ≤ n → pass i n → pass i m) (k : ℕ) :
    ∃ n, ∀ m ≥ n, ∀ i ≤ k, pass i m → ∀ j, pass i j := by
  suffices ∀ l : ℕ, ∃ n, ∀ m ≥ n, ∀ i < l, pass i m → ∀ j, pass i j from
    this (k+1) |>.imp fun _ h m hm i hi => h m hm i (Nat.lt_succ_of_le hi)
  intro l
  induction l with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ l ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases h : ∀ j, pass l j
    · refine ⟨n,fun m hm i hi hp => ?_⟩
      by_cases eq : i = l
      · exact eq.symm ▸ h
      exact hn m hm i (by omega) hp
    push Not at h
    obtain ⟨j,hj⟩ := h
    refine ⟨max n j,fun m hm i hi hp => ?_⟩
    by_cases eq : i = l
    · subst i
      exact False.elim (hj (nested l j m (by omega) hp))
    exact hn m (by omega) i (by omega) hp

/-- Joint identities propagate down a backward-asymptotic leaf.
`v n` is a nearby lift at a recurrent regular point, `w n` the
reference clock, and `rot n` transports both to the comparison date. -/
theorem transport {X C : Type*} [MetricSpace C] (R : X → C → Prop)
    {x : X} {c d : C} {v w : ℕ → C} (rot : ℕ → C → C)
    (closed : IsClosed {z | R x z}) (iso : ∀ n, Isometry (rot n))
    (ref : ∀ n, rot n (w n) = c)
    (lift : Tendsto v atTop (𝓝 d)) (recurs : Tendsto w atTop (𝓝 d))
    (propagate : ∀ᶠ n in atTop, R x (rot n (v n))) : R x c := by
  have lim : Tendsto (fun n => rot n (v n)) atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have eq (n : ℕ) : dist (rot n (v n)) c = dist (v n) (w n) := by
      rw [← ref n, (iso n).dist_eq]
    simp_rw [eq]
    simpa using lift.dist recurs
  exact closed.mem_of_tendsto lim propagate

/-- After factoring the first nonzero Taylor coefficient, a small
common positive date gives a lower bound for every nonidentity atom. -/
theorem margin {a b t m : ℝ} {k N : ℕ} (ht : 0 < t) (ht' : t ≤ 1)
    (order : k ≤ N) (hm : 0 < m) (lead : 2*m ≤ |a|) (tail : |b| ≤ m) :
    t^N*m ≤ |t^k*(a+b)| := by
  rw [abs_mul, abs_of_pos (pow_pos ht k)]
  have big : m ≤ |a+b| := by
    have h := abs_sub_abs_le_abs_sub a (a+b)
    rw [sub_add_cancel_left, abs_neg] at h
    linarith
  exact mul_le_mul (pow_le_pow_of_le_one ht.le ht' order) big hm.le (by positivity)

/-- A tube predicate may use arbitrary Boolean combinations, including
equalities. Identity atoms must transfer exactly, not to tolerance. -/
def signs (r : ℝ) : Prop × Prop := (r < 0, 0 < r)

theorem same_signs {x y m : ℝ}
    (alt : (x = 0 ∧ y = 0) ∨ (m ≤ |x| ∧ |x-y| < m)) :
    signs x = signs y := by
  rcases alt with ⟨rfl,rfl⟩ | ⟨h,d⟩
  · rfl
  obtain ⟨l,u⟩ := abs_lt.mp d
  by_cases hx : x < 0
  · rw [abs_of_neg hx] at h
    have hy : y < 0 := by linarith
    simp [signs,hx,hy,hx.not_gt,hy.not_gt]
  · rw [abs_of_nonneg (le_of_not_gt hx)] at h
    have hx' : 0 < x := by linarith
    have hy : 0 < y := by linarith
    simp [signs,hx',hy,hx,hy.not_gt]

/-- Even a tube that is just a single point at launch must include
both endpoints if these tests agree at *one* later restart date. -/
theorem obstruction {X ι : Type*} [MetricSpace X] (atom : X → ι → ℝ)
    (accept : (ι → Prop × Prop) → Prop) (terminal : Set X)
    (flow : X → X) {x y : X} {r : ℝ}
    (inside : accept (fun i => signs (atom x i)))
    (agree : ∀ i, ∃ m : ℝ, (atom x i = 0 ∧ atom y i = 0) ∨
      (m ≤ |atom x i| ∧ |atom x i - atom y i| < m))
    (restart : ∀ z, accept (fun i => signs (atom z i)) → flow z ∈ terminal)
    (small : ∀ a ∈ terminal, ∀ b ∈ terminal, dist a b < r)
    (split : r ≤ dist (flow x) (flow y)) : False := by
  have eq : (fun i => signs (atom x i)) = (fun i => signs (atom y i)) :=
    funext fun i => same_signs (agree i).choose_spec
  exact split.not_gt (small _ (restart _ inside) _ (restart _ (eq ▸ inside)))

end ThreeBody.RestartTube
