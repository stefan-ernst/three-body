module

public import ThreeBody.EndpointReadout
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-116. A computable complex radius for the positive reciprocal
lift of an arbitrary affine plane in the 18 physical coordinates. -/
@[expose] public section
namespace ThreeBody.EndpointPlane
open BlockArc BlockCheck EndpointReadout Metric Set
open Chart (CZ embed)

structure Axes where
  x : Points
  v : Points

def shift (x u v : Points) (s t : ℚ) : Points := fun i k => x i k + s*u i k + t*v i k

def probe (q : Query) (u v : Axes) (s t : ℚ) (p : ℕ) : Query :=
  ⟨q.m,shift q.x u.x v.x s t,shift q.v u.v v.v s t,q.T,p⟩

def Fits (q : Query) (u v : Axes) (D : ℚ) :=
  1 ≤ D ∧ (∀ i k, |q.x i k| + |u.x i k| + |v.x i k| ≤ D) ∧
  (∀ i k, |q.v i k| + |u.v i k| + |v.v i k| ≤ D) ∧
  ∀ i j, i ≠ j → 2 ≤ q.square i j * D^2

instance (q : Query) (u v : Axes) (D : ℚ) : Decidable (Fits q u v D) := by
  unfold Fits; infer_instance

def width (D : ℚ) := 1/(48*D^4)

variable {q : Query} {u v : Axes} {D : ℚ}

theorem large (apart : ∀ i j, i ≠ j → 0 < q.square i j) (u v : Axes) :
    ∃ k : ℕ, Fits q u v k := by
  open Filter in
    have top : Tendsto (fun n : ℕ => (n:ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
    have e : ∀ᶠ n : ℕ in atTop, Fits q u v n := by
      refine (top.eventually_ge_atTop 1).and (Eventually.and
        (eventually_all.mpr fun _ => eventually_all.mpr fun _ => top.eventually_ge_atTop _)
        (Eventually.and (eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
          top.eventually_ge_atTop _) (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)))
      by_cases h : i = j
      · simp [h]
      filter_upwards [top.eventually_ge_atTop 1,top.eventually_ge_atTop (2/q.square i j)] with n hn hn' _
      exact ((div_le_iff₀ (apart i j h)).mp hn').trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (apart i j h).le)
    exact e.exists

noncomputable section

def affine (x a b : Points) (s t : ℝ) : Body → Body → ℝ :=
  fun i k => (x i k:ℝ) + s*a i k + t*b i k

def launch (q : Query) (u v : Axes) (s t : ℝ) : Spatial.Input :=
  ⟨fun i => q.m i,affine q.x u.x v.x s t,affine q.v u.v v.v s t⟩

theorem launch_zero (q : Query) (u v : Axes) : launch q u v 0 0 = q.input := by
  simp [launch,Query.input]
  constructor <;> funext i k <;> simp [affine]

theorem probe_eq (q : Query) (u v : Axes) (s t : ℚ) (p : ℕ) :
    (probe q u v s t p).input = launch q u v s t := by
  simp [probe,Query.input,launch,shift]
  exact ⟨rfl,rfl⟩

def coord (x a b : Points) (z : Plane) (i k : Body) : ℂ :=
  x i k + z.1*a i k + z.2*b i k

def gap (q : Query) (u v : Axes) (i j : Body) (z : Plane) :=
  ∑ k, (coord q.x u.x v.x z j k - coord q.x u.x v.x z i k)^2

def lift (q : Query) (u v : Axes) (z : Plane) : CZ
  | .inl (.inl (i,k)) => coord q.x u.x v.x z i k
  | .inl (.inr (i,k)) => coord q.v u.v v.v z i k
  | .inr e => (Complex.sqrt (gap q u v (left e) (right e) z))⁻¹

theorem schwarz {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x y : E} {R B : ℝ}
    (hol : DifferentiableOn ℂ f (ball x R)) (bd : ∀ z ∈ ball x R, ‖f z‖ ≤ B)
    (hy : dist y x < R) : dist (f y) (f x) ≤ 2*B/R*dist y x := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hol _ hy
  intro z hz
  rw [mem_closedBall_iff_norm]
  have h := bd x (mem_ball_self ((dist_nonneg.trans_lt hy)))
  exact (norm_sub_le ..).trans (by linarith [bd z hz])

private theorem coord_hol (x a b : Points) (i k : Body) (z : Plane) :
    AnalyticAt ℂ (fun w => coord x a b w i k) z :=
  (analyticAt_const.add (analyticAt_fst.mul analyticAt_const)).add (analyticAt_snd.mul analyticAt_const)

private theorem coord_bound {x a b : Points}
    (size : ∀ i k, |x i k| + |a i k| + |b i k| ≤ D)
    {z : Plane} (hz : ‖z‖ ≤ 1) (i k : Body) : ‖coord x a b z i k‖ ≤ (D:ℝ) := by
  have term (w : ℂ) (hw : ‖w‖ ≤ 1) (c : ℚ) : ‖w*c‖ ≤ |(c:ℝ)| := by
    rw [norm_mul,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  have s : |(x i k:ℝ)| + |(a i k:ℝ)| + |(b i k:ℝ)| ≤ (D:ℝ) := by exact_mod_cast size i k
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..)
    (term _ ((norm_snd_le z).trans hz) _)).trans ?_)
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  linarith [term _ ((norm_fst_le z).trans hz) (a i k)]

theorem gap_hol (q : Query) (u v : Axes) (i j : Body) (z : Plane) :
    AnalyticAt ℂ (gap q u v i j) z :=
  Finset.univ.analyticAt_fun_sum fun k _ =>
    ((coord_hol _ _ _ j k z).sub (coord_hol _ _ _ i k z)).pow 2

theorem Fits.pos (a : Fits q u v D) : 0 < (D:ℝ) := by
  exact_mod_cast zero_lt_one.trans_le a.1

theorem Fits.width_lt (a : Fits q u v D) : (width D:ℝ) < 1 := by
  have h : (1:ℝ) ≤ D := by exact_mod_cast a.1
  have := a.pos
  simp only [width,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
  rw [div_lt_iff₀ (by positivity)]
  linarith [one_le_pow₀ h (n := 4)]

theorem Fits.gap_lower (a : Fits q u v D) {z : Plane} (hz : ‖z‖ ≤ (width D:ℝ))
    {i j : Body} (ne : i ≠ j) :
    1/(D:ℝ)^2 ≤ (gap q u v i j z).re := by
  have dp := a.pos
  have bd (y : Plane) (hy : y ∈ ball 0 1) : ‖gap q u v i j y‖ ≤ 12*(D:ℝ)^2 := by
    have c := coord_bound a.2.1 (mem_ball_zero_iff.mp hy).le
    apply (norm_sum_le ..).trans
    refine (Finset.sum_le_sum (g := fun _ => (2*(D:ℝ))^2) fun k _ => ?_).trans (by
      simp [Body]; linarith)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (by linarith [c i k,c j k])) _
  have h := schwarz (f := gap q u v i j) (y := z)
    (fun y _ => (gap_hol q u v i j y).differentiableAt.differentiableWithinAt) bd
    (by rw [dist_zero_right]; exact hz.trans_lt a.width_lt)
  rw [dist_zero_right,dist_eq_norm] at h
  have b := (Complex.abs_re_le_norm _).trans (h.trans
    (mul_le_mul_of_nonneg_left hz (by positivity)))
  have zero : (gap q u v i j 0).re = (q.square i j:ℝ) := by
    have e : gap q u v i j 0 = ↑(q.square i j:ℝ) := by simp [gap,coord,Query.square]
    rw [e,Complex.ofReal_re]
  rw [Complex.sub_re,zero] at b
  have e : 2*(12*(D:ℝ)^2)/1*width D ≤ 1/(D:ℝ)^2 := by
    unfold width; push_cast; field_simp; norm_num
  have big : 2/(D:ℝ)^2 ≤ (q.square i j:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast a.2.2.2 i j ne)
  rw [show 2/(D:ℝ)^2 = 1/(D:ℝ)^2 + 1/(D:ℝ)^2 by ring] at big
  linarith [(abs_le.mp (b.trans e)).1]

theorem Fits.hol (a : Fits q u v D) {z : Plane} (hz : ‖z‖ ≤ (width D:ℝ)) :
    AnalyticAt ℂ (lift q u v) z ∧ ‖lift q u v z‖ ≤ (D:ℝ) := by
  have dp := a.pos
  have pos (e : Body) : 0 < (gap q u v (left e) (right e) z).re :=
    lt_of_lt_of_le (by positivity) (a.gap_lower hz (i := left e) (j := right e)
      (by fin_cases e <;> decide))
  have size (e : Body) :
      (D:ℝ)⁻¹ ≤ ‖Complex.sqrt (gap q u v (left e) (right e) z)‖ := by
    have h := (a.gap_lower hz (i := left e) (j := right e) (by fin_cases e <;> decide)).trans
      (Complex.re_le_norm _)
    rw [one_div,← inv_pow] at h
    rw [Complex.sqrt,← Complex.ofReal_ofNat,← Complex.ofReal_inv,Complex.norm_cpow_real,
      ← one_div (2:ℝ),← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt_of_sq_le h)
  constructor
  · apply analyticAt_pi_iff.mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e)
    · exact coord_hol _ _ _ i k z
    · exact coord_hol _ _ _ i k z
    · exact ((gap_hol q u v (left e) (right e) z).cpow (analyticAt_const (v := (2:ℂ)⁻¹))
        (Complex.mem_slitPlane_iff.mpr (.inl (pos e)))).inv
        (norm_pos_iff.mp ((inv_pos.mpr dp).trans_le (size e)))
  · apply (pi_norm_le_iff_of_nonneg dp.le).mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e)
    · exact coord_bound a.2.1 (hz.trans a.width_lt.le) i k
    · exact coord_bound a.2.2.1 (hz.trans a.width_lt.le) i k
    · rw [lift,norm_inv]
      exact (inv_anti₀ (by positivity) (size e)).trans_eq (inv_inv _)

theorem Fits.real (a : Fits q u v D) {s t : ℝ} (hz : ‖point s t‖ ≤ (width D:ℝ)) :
    let b := launch q u v s t
    EndpointDomain.valid (graph b.p b.v) ∧ lift q u v (point s t) = embed (graph b.p b.v) := by
  let b := launch q u v s t
  have eq (i j) : gap q u v i j (point s t) = ↑(∑ k, (b.p j k - b.p i k)^2) := by
    simp [gap,coord,point,b,launch,affine]
  have dp := a.pos
  have pos (i j) (ne : i ≠ j) : 0 < ∑ k, (b.p j k - b.p i k)^2 := by
    have h := a.gap_lower hz ne
    rw [eq,Complex.ofReal_re] at h
    exact lt_of_lt_of_le (by positivity) h
  refine ⟨⟨fun i j ne => Real.sqrt_pos.mpr (pos i j ne),rfl⟩,?_⟩
  funext i
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · simp [lift,coord,point,graph,physical,launch,affine]
  · simp [lift,coord,point,graph,physical,launch,affine]
  · have p := pos (left e) (right e) (by fin_cases e <;> decide)
    change (Complex.sqrt (gap q u v (left e) (right e) (point s t)))⁻¹ =
      ↑(separation (b.p (left e)) (b.p (right e)))⁻¹
    rw [eq,separation,Real.sqrt_eq_rpow,Complex.ofReal_inv,Complex.ofReal_cpow p.le]
    simp [Complex.sqrt]

end
end ThreeBody.EndpointPlane
