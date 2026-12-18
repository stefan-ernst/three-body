module

public import ThreeBody.KickNormal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-131. One clock row. The sign of time is absorbed into ω.
At every join pay for three rounded evaluations, not a loss factor
per level. There is no assumption that the middle state is reachable. -/
@[expose] public noncomputable section
namespace ThreeBody.Kick
open Complex Set

def turn (ω : ℝ) := exp (ω * I)

theorem unit (ω) : ‖turn ω‖ = 1 := norm_exp_ofReal_mul_I _

theorem transport {u f : ℝ → ℂ} {ω K : ℝ}
    (rate : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (ω * I * u t + f t) t)
    (defect : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ K) :
    ‖u 1 - turn ω * u 0‖ ≤ K := by
  let g := fun t : ℝ => turn ((1-t)*ω)
  have dg (t : ℝ) : HasDerivAt g (g t * (-(ω:ℂ)*I)) t := by
    apply (((((hasDerivAt_id' t).const_sub 1).mul_const ω).ofReal_comp.mul_const I).cexp).congr_deriv
    simp [g,turn]
  have h : ‖g 1*u 1 - g 0*u 0‖ ≤ K := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => g t*u t)
      (f' := fun t => g t*f t)
    · intro t ht
      exact (((dg t).fun_mul (rate t ht)).congr_deriv (by ring)).hasDerivWithinAt
    · intro t ht
      rw [norm_mul,show ‖g t‖ = 1 from unit _,one_mul]
      exact defect t (Ico_subset_Icc_self ht)
  simpa [g,turn] using h

/-- Common transfer for the two oscillators. `u` is the raw complex
coordinate and `p` its polynomial correction. The input estimates are
on their separate rates, before cancellation of the secular term. -/
theorem oscillator {d T ω : ℝ} (pos : 0 ≤ d) (horizon : |T| * d ≤ 14)
    (u p g h du dp : ℝ → ℂ)
    (rates : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (du t) t ∧ HasDerivAt p (dp t) t)
    (eqn : ∀ t ∈ Icc (0:ℝ) 1,
      g t + d*h t = ω * I * (u t + d*p t))
    (bounds : ∀ t ∈ Icc (0:ℝ) 1, ‖p t‖ ≤ 60 ∧
      ‖du t - g t‖ ≤ 512 * |T| * d^2 ∧ ‖dp t - h t‖ ≤ 3584 * |T| * d) :
    ‖u 1 - turn ω * u 0‖ ≤ 57464*d := by
  let F := fun t => u t + d*p t
  let E := fun t => (du t - g t) + d*(dp t - h t)
  have le : ‖F 1 - turn ω * F 0‖ ≤ 4096 * |T| * d^2 := by
    apply transport (f := E)
    · intro t ht
      obtain ⟨x,y⟩ := rates t ht
      apply (x.fun_add (y.const_mul (d:ℂ))).congr_deriv
      unfold F E
      rw [← eqn t ht]
      ring
    · intro t ht
      obtain ⟨_,x,y⟩ := bounds t ht
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
      linarith [mul_le_mul_of_nonneg_left y pos]
  rw [show u 1 - turn ω * u 0 = F 1 - turn ω * F 0 -
    d*(p 1 - turn ω * p 0) by unfold F; ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
  have c := norm_sub_le (p 1) (turn ω * p 0)
  rw [norm_mul,unit,one_mul] at c
  have small : ‖p 1 - turn ω*p 0‖ ≤ 120 := by
    linarith [(bounds 0 ⟨le_rfl,zero_le_one⟩).1,(bounds 1 ⟨zero_le_one,le_rfl⟩).1]
  linarith [mul_le_mul_of_nonneg_left small pos,mul_le_mul_of_nonneg_right horizon pos]

/-- Freeze the action before integrating. `l` is the derivative of
the correction along the linear field, `r` the first perturbation of
the raw coordinate. Their homological identity is at variable action. -/
theorem freeze {d T ω k : ℝ} (pos : 0 ≤ d) (horizon : |T| * d ≤ 14)
    (freq : |ω*k| ≤ 1) (u p r l du dp : ℝ → ℂ) (J : ℝ → ℝ)
    (rates : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (du t) t ∧ HasDerivAt p (dp t) t)
    (law : ∀ t ∈ Icc (0:ℝ) 1,
      r t + l t = ω * I * (p t - k*J t*u t))
    (bounds : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ 2 ∧ ‖p t‖ ≤ 60 ∧ |J t-1| ≤ 20*d ∧
      ‖du t - T*(ω*I*u t + d*r t)‖ ≤ 512 * |T| * d^2 ∧
      ‖dp t - T*l t‖ ≤ 3000 * |T| * d) :
    ‖u 1 - turn (T*ω*(1-k*d)) * u 0‖ ≤ 57464*d := by
  let g := fun t => (T:ℂ)*(ω*I*u t + d*r t)
  let h := fun t => (T:ℂ)*l t + (T:ℂ)*(ω*k:ℝ)*I*((J t-1:ℝ)*u t - d*p t)
  apply oscillator pos horizon u p g h du dp rates
  · intro t ht
    unfold g h
    rw [show r t = _ from eq_sub_of_add_eq (law t ht)]
    push_cast
    ring
  intro t ht
  obtain ⟨hu,hp,hj,hd,hl⟩ := bounds t ht
  refine ⟨hp,hd,?_⟩
  unfold h
  rw [← sub_sub]
  apply (norm_sub_le ..).trans
  simp only [norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
  have e : ‖(J t-1:ℝ)*u t - d*p t‖ ≤ 100*d := by
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
    linarith [mul_le_mul hj hu (norm_nonneg _) (by positivity),mul_le_mul_of_nonneg_left hp pos]
  have cost := mul_le_mul (mul_le_of_le_one_right (abs_nonneg T) freq) e
    (norm_nonneg _) (abs_nonneg _)
  rw [abs_mul] at cost
  linarith [show 0 ≤ |T| * d by positivity]

/-- The two raw coordinates and their corrections, in the orientation
where both free oscillators rotate by a positive angle. -/
def plane (a b : ℝ) : ℂ := a - I*b
def axis (w z v : ℝ) : ℂ := v + I*w*z

theorem modes (a b z v w : ℝ) (hw : w^2 = 6) :
    plane (-12/161*v*vertical a z v) (radial a z v + 6/161*z*vertical a z v) +
      plane (D A a b z v) (D B a b z v) =
        I * (plane (A a b z v) (B a b z v) - (41/644:ℝ)*action z v*plane a b) ∧
    (vertical a z v:ℂ) + axis w (D Z a b z v) (D V a b z v) =
      w*I * (axis w (Z a b z v) (V a b z v) - (753/5152:ℝ)*action z v*axis w z v) := by
  obtain ⟨ha,hb,hz,hv,_⟩ := normalize a b z v
  rw [eq_add_of_sub_eq ha,eq_sub_of_add_eq (eq_sub_of_add_eq hb),hz,eq_sub_of_add_eq hv]
  constructor <;> apply Complex.ext <;> simp [plane,axis] <;> ring_nf
  rw [hw]
  ring

-- No frequency correction is part of these input tests.
def LocalRates (d T ω : ℝ) (u p r l : ℝ → ℂ) (J : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ p t ∧
    ‖u t‖ ≤ 2 ∧ ‖p t‖ ≤ 60 ∧ |J t-1| ≤ 20*d ∧
    ‖deriv u t - T*(ω*I*u t + d*r t)‖ ≤ 512 * |T| * d^2 ∧
    ‖deriv p t - T*l t‖ ≤ 3000 * |T| * d

theorem clocks {d T w : ℝ} (pos : 0 ≤ d) (horizon : |T| * d ≤ 14)
    (hw : w^2 = 6) (a b z v : ℝ → ℝ)
    (initial : a 0 = -6/161 ∧ b 0 = 0 ∧ z 0 = 0 ∧ v 0 = 1)
    (hr : LocalRates d T 1 (fun t => plane (a t) (b t))
      (fun t => plane (A (a t) (b t) (z t) (v t)) (B (a t) (b t) (z t) (v t)))
      (fun t => plane (-12/161*v t*vertical (a t) (z t) (v t))
        (radial (a t) (z t) (v t) + 6/161*z t*vertical (a t) (z t) (v t)))
      (fun t => plane (D A (a t) (b t) (z t) (v t)) (D B (a t) (b t) (z t) (v t)))
      (fun t => action (z t) (v t)))
    (hz : LocalRates d T w (fun t => axis w (z t) (v t))
      (fun t => axis w (Z (a t) (b t) (z t) (v t)) (V (a t) (b t) (z t) (v t)))
      (fun t => vertical (a t) (z t) (v t))
      (fun t => axis w (D Z (a t) (b t) (z t) (v t)) (D V (a t) (b t) (z t) (v t)))
      (fun t => action (z t) (v t))) :
    ‖plane (a 1) (b 1) - turn (T*(1-41/644*d)) * (-6/161)‖ ≤ 57464*d ∧
    ‖axis w (z 1) (v 1) - turn (T*w*(1-753/5152*d))‖ ≤ 57464*d := by
  have useRates {ω k : ℝ} {u p r l : ℝ → ℂ} {J : ℝ → ℝ}
      (h : LocalRates d T ω u p r l J) (freq : |ω*k| ≤ 1)
      (law : ∀ t, r t + l t = ω * I * (p t - k*J t*u t)) :=
    freeze pos horizon freq u p r l (deriv u) (deriv p) J
      (fun t ht => ⟨(h t ht).1.hasDerivAt,(h t ht).2.1.hasDerivAt⟩)
      (fun t _ => law t) (fun t ht => (h t ht).2.2)
  obtain ⟨ha,hb,hz₀,hv⟩ := initial
  constructor
  · have r := useRates (k := 41/644) hr (by norm_num) (fun t => by
      rw [ofReal_one,one_mul]
      exact (modes _ _ _ _ w hw).1)
    simpa [ha,hb,plane] using r
  · have freq : |w*(753/5152)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (w+3),sq_nonneg (w-3)]
    have s := useRates hz freq (fun t => (modes _ _ _ _ w hw).2)
    simpa [hz₀,hv,axis] using s

variable {U A x y z : ℂ} {δ W R : ℝ}

theorem replace (row : ‖U-A‖ ≤ δ) (box : ‖x‖ ≤ 2) :
    ‖y-A*x‖ ≤ ‖y-U*x‖ + 2*δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (U*x) _).trans
  rw [← sub_mul,norm_mul,mul_comm (2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul row box (norm_nonneg _) ((norm_nonneg _).trans row))

theorem base (row : ‖U-A‖ ≤ δ) (box : ‖x‖ ≤ 2)
    (flow : ‖y-U*x‖ ≤ W-8*δ) : ‖y-A*x‖ ≤ W-6*δ := by
  linarith [replace (y := y) row box]

theorem spend (unitU : ‖U‖ = 1) (row : ‖U-A‖ ≤ δ) (box : ‖x‖ ≤ 2)
    (pass : ‖y-A*x‖ ≤ W-6*δ) : ‖y-U*x‖ ≤ W ∧ ‖y‖ ≤ ‖x‖+W := by
  have err := replace (y := y) (show ‖A-U‖ ≤ δ by rw [norm_sub_rev]; exact row) box
  have h := norm_le_norm_sub_add y (U*x)
  rw [norm_mul,unitU,one_mul] at h
  constructor <;> linarith [norm_nonneg (U-A)]

theorem join {A₂ : ℂ} (unitU : ‖U‖ = 1) (row : ‖U-A‖ ≤ δ) (next : ‖U^2-A₂‖ ≤ δ)
    (cap : R ≤ 2) (start : ‖x‖ ≤ R-2*W) (nn : 0 ≤ W)
    (first : ‖y-A*x‖ ≤ W-6*δ) :
    ‖y‖ ≤ R-W ∧ (‖z-A*y‖ ≤ W-6*δ → ‖z-A₂*x‖ ≤ 2*W-6*δ) := by
  have hx : ‖x‖ ≤ 2 := by linarith
  have hy : ‖y‖ ≤ R-W := by linarith [(spend unitU row hx first).2]
  refine ⟨hy,fun second => ?_⟩
  apply (replace next hx).trans
  rw [show z-U^2*x = (z-U*y)+U*(y-U*x) by ring]
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,unitU,one_mul]
  have back : ‖A-U‖ ≤ δ := by rw [norm_sub_rev]; exact row
  linarith [replace (y := y) back hx,replace (y := z) back (show ‖y‖ ≤ 2 by linarith)]

/-- On a signed segment rescaled to [0,1], integrate only the error
left after subtracting the oscillatory primitive. No angle estimate
or averaged radial position is assumed. -/
theorem azimuth {d T : ℝ} (pos : 0 ≤ d) (horizon : |T| * d ≤ 14)
    (θ a b z v e g h : ℝ → ℝ)
    (start : θ 0 = 0 ∧ b 0 = 0 ∧ z 0 = 0)
    (rates : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt θ (T*(1-2*d*(a t + forced (z t) (v t))) + e t) t ∧
      HasDerivAt b (-T*a t + g t) t ∧ HasDerivAt z (T*v t) t ∧
      HasDerivAt v (-6*T*z t + h t) t)
    (bounds : ∀ t ∈ Icc (0:ℝ) 1,
      |b t| ≤ 1/4 ∧ |z t| ≤ 1/2 ∧ |v t| ≤ 11/10 ∧
      |action (z t) (v t)-1| ≤ 20*d ∧
      |e t| ≤ |T| * d^2 ∧ |g t| ≤ |T| * d ∧ |h t| ≤ 5*|T| * d) :
    |θ 1 - (1-d/14)*T| ≤ 71*d := by
  let P (t : ℝ) := -2*b t + 1/322*z t*v t
  let L (t : ℝ) := θ t + d*P t - (1-d/14)*T*t
  let E (t : ℝ) := e t - 2*d*g t + d/322*z t*h t -
    d*T/14*(action (z t) (v t)-1)
  have dl (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt L (E t) t := by
    obtain ⟨dt,db,dz,dv⟩ := rates t ht
    have dp := (db.const_mul (-2)).fun_add ((dz.const_mul (1/322)).fun_mul dv)
    apply ((dt.fun_add (dp.const_mul d)).fun_sub
      ((hasDerivAt_id' t).const_mul ((1-d/14)*T))).congr_deriv
    unfold E action forced
    ring
  have bound : ‖L 1 - L 0‖ ≤ 5*|T| * d^2 := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := E) (fun t ht => (dl t ht).hasDerivWithinAt)
    intro t ht
    obtain ⟨_,hz,_,act,he,hg,hh⟩ := bounds t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    unfold E
    apply (abs_sub ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    apply (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl).trans
    simp only [abs_mul,abs_div,abs_of_nonneg pos]
    norm_num
    have zh := mul_le_mul hz hh (abs_nonneg _) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hg pos,mul_le_mul_of_nonneg_left zh pos,
      mul_le_mul_of_nonneg_left act (show 0 ≤ d*|T| by positivity),
      show 0 ≤ |T| * d^2 by positivity]
  have last : |P 1| ≤ 1 := by
    obtain ⟨hb,hz,hv,_⟩ := bounds 1 ⟨zero_le_one,le_rfl⟩
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    norm_num
    linarith [mul_le_mul hz hv (abs_nonneg _) (by norm_num)]
  have h0 : L 0 = 0 := by simp [L,P,start.1,start.2.1,start.2.2]
  rw [h0,sub_zero,Real.norm_eq_abs] at bound
  have small : |d*P 1| ≤ d := by
    rw [abs_mul,abs_of_nonneg pos]; exact mul_le_of_le_one_right pos last
  rw [show θ 1 - (1-d/14)*T = L 1 - d*P 1 by unfold L; ring]
  apply (abs_sub ..).trans
  linarith [mul_le_mul_of_nonneg_right horizon pos]

end ThreeBody.Kick
