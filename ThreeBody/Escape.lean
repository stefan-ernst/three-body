module

public import ThreeBody.BoundedFlow
public import ThreeBody
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expanding isosceles triangles. The half-base x and altitude y have
different initial rates. A bounded auxiliary field gives existence; a
comparison proves that all cutoffs are inactive for the entire future. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape
open Set Filter Topology

def leg (x y : ℝ) := Real.sqrt (x^2 + y^2)
def fx (μ x y : ℝ) := -μ / (4*x^2) - μ*x / leg x y ^ 3
def fy (μ x y : ℝ) := -3*μ*y / leg x y ^ 3

variable {μ x y d t : ℝ}

theorem force_bounds (hm : 0 < μ) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    (-2*μ/d^2 ≤ fx μ x y ∧ fx μ x y ≤ -μ/(4*x^2)) ∧
    (-3*μ/d^2 ≤ fy μ x y ∧ fy μ x y ≤ 0) := by
  have px := hd.trans_le hx
  have py := hd.trans_le hy
  have xle : x ≤ leg x y := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have yle : y ≤ leg x y := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have dl := hx.trans xle
  have pl := hd.trans_le dl
  have aux (z : ℝ) (hz : z ≤ leg x y) : μ*z / leg x y ^ 3 ≤ μ/d^2 := by
    calc
      _ ≤ μ*leg x y / leg x y ^ 3 := by gcongr
      _ = μ / leg x y ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have f : μ/(4*x^2) ≤ μ/d^2 := by
    apply div_le_div_of_nonneg_left hm.le (by positivity)
    nlinarith [pow_le_pow_left₀ hd.le hx 2]
  have u := aux x xle
  have v := aux y yle
  have sx : 0 ≤ μ*x / leg x y ^ 3 := by positivity
  have sy : 0 ≤ μ*y / leg x y ^ 3 := by positivity
  unfold fx fy
  simp only [div_eq_mul_inv] at f u v sx sy ⊢
  constructor <;> constructor <;> linarith

-- Comparison on the forward ray, including its left endpoint.
theorem increasing {f g : ℝ → ℝ} (df : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, 0 ≤ g t) : MonotoneOn f (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg t (interior_subset ht))

theorem compare {f g u v : ℝ → ℝ} (df : ∀ t ≥ 0, HasDerivAt f (u t) t)
    (dg : ∀ t ≥ 0, HasDerivAt g (v t) t) (h0 : f 0 ≤ g 0)
    (h : ∀ t ≥ 0, u t ≤ v t) (ht : 0 ≤ t) : f t ≤ g t := by
  have mono := increasing (fun s hs => (dg s hs).fun_sub (df s hs))
    (fun s hs => sub_nonneg.mpr (h s hs))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (mono le_rfl ht ht))

theorem line_deriv (a b t : ℝ) : HasDerivAt (fun s => a + b*s) b t := by
  simpa using ((hasDerivAt_id' t).const_mul b).const_add a

theorem impulse_deriv (a b c : ℝ) (h : 0 ≤ c) (ht : 0 ≤ t) :
    HasDerivAt (fun s => a - b*s/(1+c*s)) (-b/(1+c*t)^2) t := by
  apply ((((hasDerivAt_id' t).const_mul b).fun_div (line_deriv 1 c t)
    (by positivity)).const_sub a).congr_deriv
  ring

theorem velocity_bounds {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (df : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, -b/(1+t)^2 ≤ g t ∧ g t ≤ 0) (ht : 0 ≤ t) :
    f 0 - b ≤ f t ∧ f t ≤ f 0 := by
  constructor
  · have h := compare (fun s hs => impulse_deriv (f 0) b 1 one_pos.le hs) df
      (by simp) (fun s hs => by simpa using (hg s hs).1) ht
    apply le_trans _ h
    apply sub_le_sub_left
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · exact compare df (fun s _ => hasDerivAt_const s (f 0)) le_rfl
      (fun s hs => (hg s hs).2) ht

abbrev State := Fin 4 → ℝ
private def clip (s : ℝ) := min 7 (max 0 s)
private def floorAt (t : ℝ) := max 1 (1+t)
private def guardState (p : ℝ × State) : State :=
  ![max (floorAt p.1) (p.2 0), max (floorAt p.1) (p.2 1), clip (p.2 2), clip (p.2 3)]

private def raw (μ : ℝ) (s : State) : State :=
  ![s 2, s 3, fx μ (s 0) (s 1), fy μ (s 0) (s 1)]

private def field (μ t : ℝ) (s : State) := raw μ (guardState (t,s))

private theorem guard_lip : LipschitzWith 1 guardState := by
  have ev (i : Fin 4) : LipschitzWith 1 (fun p : ℝ × State => p.2 i) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact (dist_le_pi_dist p.2 q.2 i).trans (le_max_right _ _)
  have fl : LipschitzWith 1 (fun p : ℝ × State => floorAt p.1) := by
    simpa only [zero_add, floorAt] using
      (((LipschitzWith.const (1 : ℝ)).add (LipschitzWith.prod_fst (β := State))).const_max 1)
  have coord (i : Fin 4) : LipschitzWith 1 (fun p => guardState p i) := by
    fin_cases i
    · simpa [guardState] using fl.max (ev 0)
    · simpa [guardState] using fl.max (ev 1)
    · exact ((ev 2).const_max 0).const_min 7
    · exact ((ev 3).const_max 0).const_min 7
  exact LipschitzWith.of_dist_le_mul fun p q =>
    (dist_pi_le_iff (by positivity)).mpr fun i => (coord i).dist_le_mul p q

private theorem field_lip (μ : ℝ) : LocallyLipschitz (Function.uncurry (field μ)) := by
  intro p
  have h0 : 0 < guardState p 0 := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_left _ _))
  have h1 : 0 < (guardState p 0)^2 + (guardState p 1)^2 := by positivity
  have hd : ContDiffAt ℝ 1 (raw μ) (guardState p) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [raw, fx, fy, leg] <;> fun_prop (disch := positivity)
  obtain ⟨K, s, hs, hk⟩ := hd.exists_lipschitzOnWith
  exact ⟨K * 1, guardState ⁻¹' s, guard_lip.continuous.continuousAt hs,
    hk.comp guard_lip.lipschitzOnWith (mapsTo_preimage _ _)⟩

private theorem guarded_bounds (hm : 0 < μ) (t : ℝ) (s : State) :
    (-2*μ/(floorAt t)^2 ≤ field μ t s 2 ∧ field μ t s 2 ≤ 0) ∧
    (-3*μ/(floorAt t)^2 ≤ field μ t s 3 ∧ field μ t s 3 ≤ 0) := by
  have hp : 0 < floorAt t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := force_bounds hm hp (le_max_left _ (s 0)) (le_max_left _ (s 1))
  exact ⟨⟨h.1.1, h.1.2.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))⟩,
    h.2⟩

private theorem field_bound (hm : 0 < μ) (hμ : μ ≤ 1) (t : ℝ) (s : State) :
    ‖field μ t s‖ ≤ 7 := by
  have lo : 1 ≤ floorAt t := le_max_left _ _
  have hp : 1 ≤ (floorAt t)^2 := one_le_pow₀ lo
  have h := guarded_bounds hm t s
  have clip_bound (u : ℝ) : |clip u| ≤ 7 := by
    unfold clip
    exact abs_le.mpr ⟨le_min (by norm_num) ((by norm_num : (-7:ℝ) ≤ 0).trans
      (le_max_left _ _)), min_le_left _ _⟩
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact clip_bound (s 2)
  · exact clip_bound (s 3)
  · exact abs_le.mpr ⟨le_trans ((le_div_iff₀ (by linarith : 0 < (floorAt t)^2)).mpr
      (by linarith)) h.1.1, h.1.2.trans (by norm_num)⟩
  · exact abs_le.mpr ⟨le_trans ((le_div_iff₀ (by linarith : 0 < (floorAt t)^2)).mpr
      (by linarith)) h.2.1, h.2.2.trans (by norm_num)⟩

structure Flight (μ : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  x0 : x 0 = 1
  y0 : y 0 = 1
  u0 : u 0 = 3
  v0 : v 0 = 7
  dx : ∀ t ≥ 0, HasDerivAt x (u t) t
  dy : ∀ t ≥ 0, HasDerivAt y (v t) t
  du : ∀ t ≥ 0, HasDerivAt u (fx μ (x t) (y t)) t
  dv : ∀ t ≥ 0, HasDerivAt v (fy μ (x t) (y t)) t
  xb : ∀ t ≥ 0, 1+t ≤ x t ∧ x t ≤ 1+3*t
  yb : ∀ t ≥ 0, 1+4*t ≤ y t
  ub : ∀ t ≥ 0, 1 ≤ u t

theorem exists_flight (hm : 0 < μ) (hμ : μ ≤ 1) : Nonempty (Flight μ) := by
  obtain ⟨z, h0, hd⟩ := bounded_flow (field_lip μ) 7 (by simpa using field_bound hm hμ)
    ![1,1,3,7]
  have der (i : Fin 4) (t : ℝ) := hasDerivAt_pi.mp (hd t) i
  have ub (t : ℝ) (ht : 0 ≤ t) : 1 ≤ z t 2 ∧ z t 2 ≤ 3 := by
    have h := velocity_bounds (b := 2*μ) (by positivity) (fun s _ => der 2 s)
      (fun s hs => by simpa [floorAt, max_eq_right (le_add_of_nonneg_right hs), neg_mul]
        using (guarded_bounds hm s (z s)).1) ht
    simp [h0] at h
    constructor <;> linarith
  have vb (t : ℝ) (ht : 0 ≤ t) : 4 ≤ z t 3 ∧ z t 3 ≤ 7 := by
    have h := velocity_bounds (b := 3*μ) (by positivity) (fun s _ => der 3 s)
      (fun s hs => by simpa [floorAt, max_eq_right (le_add_of_nonneg_right hs), neg_mul]
        using (guarded_bounds hm s (z s)).2) ht
    simp [h0] at h
    constructor <;> linarith
  have dx (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => z s 0) (z t 2) t := by
    have h := ub t ht
    simpa [field, raw, guardState, clip, max_eq_right (by linarith : 0 ≤ z t 2),
      min_eq_right (by linarith : z t 2 ≤ 7)] using der 0 t
  have dy (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => z s 1) (z t 3) t := by
    have h := vb t ht
    simpa [field, raw, guardState, clip, max_eq_right (by linarith : 0 ≤ z t 3),
      min_eq_right h.2] using der 1 t
  have xb (t : ℝ) (ht : 0 ≤ t) : 1+t ≤ z t 0 := by
    simpa using compare (fun s _ => line_deriv 1 1 s) dx (by simp [h0])
      (fun s hs => (ub s hs).1) ht
  have yb (t : ℝ) (ht : 0 ≤ t) : 1+4*t ≤ z t 1 :=
    compare (fun s _ => line_deriv 1 4 s) dy (by simp [h0]) (fun s hs => (vb s hs).1) ht
  have free (t : ℝ) (ht : 0 ≤ t) : guardState (t,z t) = z t := by
    have hu := ub t ht
    have hv := vb t ht
    have hy := yb t ht
    funext i
    fin_cases i <;> simp [guardState, floorAt, clip, max_eq_right (le_add_of_nonneg_right ht),
      max_eq_right (xb t ht), max_eq_right (by linarith : 1+t ≤ z t 1),
      max_eq_right (by linarith : 0 ≤ z t 2), max_eq_right (by linarith : 0 ≤ z t 3),
      min_eq_right (by linarith : z t 2 ≤ 7), min_eq_right hv.2]
  refine ⟨⟨fun t => z t 0, fun t => z t 1, fun t => z t 2, fun t => z t 3,
    by simp [h0], by simp [h0], by simp [h0], by simp [h0], dx, dy, ?_, ?_, ?_, yb,
    fun t ht => (ub t ht).1⟩⟩
  · intro t ht
    simpa [field, free t ht, raw] using der 2 t
  · intro t ht
    simpa [field, free t ht, raw] using der 3 t
  · exact fun t ht => ⟨xb t ht, compare dx (fun s _ => line_deriv 1 3 s)
      (by simp [h0]) (fun s hs => (ub s hs).2) ht⟩

end ThreeBody.Escape
