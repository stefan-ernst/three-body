module

public import AxialSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-52: compare the corrected radius and the axial motion with two
constant-frequency oscillators on a finite physical-time interval. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial
open Real Set

/-- Project at each instant onto the first coordinate at the target date.
Differentiating the rotating projection leaves just the two defects. -/
private theorem project {x y : ℝ → ℝ} {ω T D : ℝ} (ht : 0 ≤ T)
    (rates : ∀ s ∈ Icc 0 T, ∃ e f : ℝ,
      HasDerivAt x (ω*y s + e) s ∧ HasDerivAt y (-ω*x s + f) s ∧ |e| + |f| ≤ D) :
    |x T - (cos (ω*T)*x 0 + sin (ω*T)*y 0)| ≤ D*T := by
  let θ := fun s => ω*(T-s)
  let p := fun s => cos (θ s)*x s + sin (θ s)*y s
  have hp (s) (hs : s ∈ Icc 0 T) : HasDerivAt p (deriv p s) s ∧ |deriv p s| ≤ D := by
    obtain ⟨e,f,hx,hy,hd⟩ := rates s hs
    have ha : HasDerivAt θ (-ω) s := by
      convert ((hasDerivAt_id' s).const_sub T).const_mul ω using 1
      ring
    have h : HasDerivAt p (cos (θ s)*e + sin (θ s)*f) s := by
      convert (ha.cos.mul hx).add (ha.sin.mul hy) using 1
      ring
    rw [h.deriv]
    refine ⟨h,(abs_add_le ..).trans ?_⟩
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))).trans hd
  have a := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=p) (f':=deriv p) (C:=D) (fun s hs => (hp s hs).1.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact (hp s hs).2)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [p,θ,Real.norm_eq_abs,abs_of_nonneg ht] using a

variable {b t : ℝ} {r v z w d : ℝ → ℝ}

private theorem axial_comparison (h : Reduced b r v z w d) (ht : 0 ≤ t)
    (hg : ∀ s ∈ Icc 0 t, |axialRem (z s) (d s)| ≤ 24*b^3) :
    |√2*z t - b*sin (√2*t)| ≤ 24*b^3*t ∧
    |w t - b*cos (√2*t)| ≤ 24*b^3*t := by
  let x := fun s => √2*z s
  have hx (s) : HasDerivAt x (√2*w s) s := (h.hz s).const_mul _
  have hw (s) : HasDerivAt w (-(√2)*x s + axialRem (z s) (d s)) s := by
    convert h.hw s using 1
    unfold x axialRem
    rw [neg_mul,← mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  constructor
  · have a := project (ω:=√2) (x:=x) (y:=w) (D:=24*b^3) ht fun s hs =>
      ⟨0,_,by simpa using hx s,hw s,by simpa using hg s hs⟩
    simpa [x,h.z0,h.w0,mul_comm b] using a
  · have a := project (ω:= -√2) (x:=w) (y:=x) (D:=24*b^3) ht fun s hs =>
      ⟨_,0,hw s,by simpa using hx s,by simpa using hg s hs⟩
    simpa [x,h.z0,h.w0,neg_mul,mul_comm b] using a

section Radial

variable (h : Reduced b r v z w d) (hz : ∀ s, |z s| ≤ b) (hw : ∀ s, |w s| ≤ b)
  (raw : ∀ s, |r s-1| ≤ 2*b^2 →
    |radialRem (r s) (z s) (d s)| ≤ 128*b^4 ∧
    |axialRem (z s) (d s)| ≤ 24*b^3 ∧ |d s-r s-z s^2/2| ≤ 4*b^4)
include h hz hw raw

private theorem radial_comparison (ht : 0 ≤ t)
    (tube : ∀ s ∈ Icc 0 t, |r s-1| ≤ 2*b^2) :
    |Y (r t) (z t) (w t) - cos t*(-18*b^2/49)| ≤ 160*b^4*t := by
  have a := project (x:=fun s => Y (r s) (z s) (w s)) (y:=fun s => V (v s) (z s) (w s))
      (ω:=1) (D:=160*b^4) ht (by
    intro s hs
    obtain ⟨hf,hg,_⟩ := raw s (tube s hs)
    obtain ⟨hy,hv⟩ := corrected_rates (h.hr s) (h.hz s) (h.hv s) (h.hw s)
    refine ⟨defectY (w s) (axialRem (z s) (d s)),
      defectV (z s) (radialRem (r s) (z s) (d s)) (axialRem (z s) (d s)),
      by simpa using hy,by simpa using hv,?_⟩
    exact (quartic_defect (hz s) (hw s) hf hg).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  simpa [h.r0,h.v0,h.z0,h.w0,(corrected_launch b).1,(corrected_launch b).2.1] using a

/-- The accumulated error and both quadratic correction terms leave a
strict margin at the boundary of the region used by the raw estimates. -/
private theorem radial_tube (hb : 0 < b) (window : (1+t)*b^2 ≤ 1/32768) :
    ∀ s ∈ Icc 0 t, |r s-1| ≤ 2*b^2 := by
  have hc : Continuous (fun s => |r s-1|) :=
    ((continuous_iff_continuousAt.mpr fun s => (h.hr s).continuousAt).sub continuous_const).abs
  have closed := (isClosed_le hc (continuous_const (y:=2*b^2))).inter
    (isClosed_Icc (a:=(0:ℝ)) (b:=t))
  suffices Icc 0 t ⊆ {s | |r s-1| ≤ 2*b^2} from fun _ hs => this hs
  apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
  · change |r 0-1| ≤ 2*b^2
    rw [h.r0,sub_self,abs_zero]
    positivity
  intro s hs prior
  have e := radial_comparison h hz hw raw hs.1 (fun _ hu => prior hu)
  have htime : s*b^2 ≤ 1/32768 :=
    (mul_le_mul_of_nonneg_right (show s ≤ 1+t by linarith [hs.2]) (sq_nonneg b)).trans window
  have hy : |Y (r s) (z s) (w s)| ≤ b^2/2 := by
    have a := abs_sub_le (Y (r s) (z s) (w s)) (cos s*(-18*b^2/49)) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonpos (show -18*b^2/49 ≤ 0 by
      linarith [sq_nonneg b])] at a
    linarith only [a,e,mul_le_mul_of_nonneg_right htime (sq_nonneg b),
      mul_le_mul_of_nonneg_right (abs_cos_le_one s) (sq_nonneg b),sq_nonneg b]
  have tight : |r s-1| < 2*b^2 := by
    have z2 : z s ^ 2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hz s) 2
    have w2 : w s ^ 2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hw s) 2
    unfold Y at hy
    obtain ⟨lo,hi⟩ := abs_le.mp hy
    apply abs_lt.mpr
    constructor <;> linarith [sq_nonneg (z s),sq_nonneg (w s),sq_pos_of_pos hb]
  exact mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (hc.continuousAt.eventually (gt_mem_nhds tight)) fun _ hx => hx.le)

end Radial

private theorem square_error {x y : ℝ} (hx : |x| ≤ 2*b) (hy : |y| ≤ b)
    (he : |x-y| ≤ 24*b^3*t) : |x^2-y^2| ≤ 72*b^4*t := by
  rw [sq_sub_sq,abs_mul]
  have a : |x+y| ≤ 3*b := (abs_add_le ..).trans (by linarith)
  exact (mul_le_mul a he (abs_nonneg _) ((abs_nonneg _).trans a)).trans (le_of_eq (by ring))

private theorem prediction_eq (b t : ℝ) :
    prediction b t = 1 + cos t*(-18*b^2/49) +
      103/196*(b*sin (√2*t))^2 + 18/49*(b*cos (√2*t))^2 := by
  rw [prediction,mul_assoc 2,cos_two_mul,mul_pow b (sin _),Real.sin_sq]
  ring

theorem Reduced.forecast (h : Reduced b r v z w d) (hb : 0 < b) (small : b ≤ 1/256)
    (hz : ∀ t, |z t| ≤ b) (hw : ∀ t, |w t| ≤ b)
    (raw : ∀ t, |r t-1| ≤ 2*b^2 →
      |radialRem (r t) (z t) (d t)| ≤ 128*b^4 ∧ |axialRem (z t) (d t)| ≤ 24*b^3 ∧
      |d t-r t-z t^2/2| ≤ 4*b^4)
    {t : ℝ} (ht : 0 ≤ t) (short : t*b^2 ≤ 1/65536) :
    |d t-prediction b t| ≤ 512*(1+t)*b^4 := by
  have window : (1+t)*b^2 ≤ 1/32768 := by
    linarith only [short,pow_le_pow_left₀ hb.le small 2]
  have tube := radial_tube h hz hw raw hb window
  have radial := radial_comparison h hz hw raw ht tube
  obtain ⟨ez,ew⟩ := axial_comparison h ht (fun s hs => (raw s (tube s hs)).2.1)
  have scale : |√2*z t| ≤ 2*b := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (by norm_num [Real.sqrt_le_iff]) (hz t) (abs_nonneg _) (by norm_num)
  have amp {u : ℝ} (hu : |u| ≤ 1) : |b*u| ≤ b := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le hu
  have z2 := square_error scale (amp (abs_sin_le_one _)) ez
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at z2
  have w2 := square_error ((hw t).trans (show b ≤ 2*b by linarith)) (amp (abs_cos_le_one _)) ew
  have side := (raw t (tube t (right_mem_Icc.mpr ht))).2.2
  unfold Y at radial
  rw [prediction_eq]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp side,abs_le.mp radial,abs_le.mp z2,abs_le.mp w2,
    show 0 ≤ b^4*t by positivity,show 0 ≤ b^4 by positivity]

end ThreeBody.Foundation.Axial
