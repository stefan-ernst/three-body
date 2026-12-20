module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-151. Change speed on the rotation section. A sliding integral
of transverse squared length sees just a one-step difference. -/
@[expose] public noncomputable section
namespace ThreeBody.SectionClock
open Set

/-- `x,y` are the clock marker; `u,v` are their variations. The two
identities say unit angular speed and its linearization. No angle chart
or choice of a lifted argument is needed. -/
theorem row {x y u v : ℝ → ℝ} {t p q a b : ℝ}
    (dx : HasDerivAt x p t) (dy : HasDerivAt y q t)
    (du : HasDerivAt u a t) (dv : HasDerivAt v b t)
    (nz : x t ^ 2 + y t ^ 2 ≠ 0)
    (rate : x t*q-y t*p = x t^2+y t^2)
    (tangent : u t*q + x t*b - v t*p - y t*a = 2*(x t*u t+y t*v t)) :
    HasDerivAt (fun s => (x s*v s-y s*u s)/(x s^2+y s^2)) 0 t := by
  apply (((dx.mul dv).sub (dy.mul du)).div ((dx.pow 2).add (dy.pow 2)) nz).congr_deriv
  apply div_eq_zero_iff.mpr
  left
  norm_num
  linear_combination (x t^2+y t^2)*tangent - 2*(x t*u t+y t*v t)*rate

/-- Marker `(w,z)` for the vertical oscillator `z'' = -k z`.
The speed bound is uniform even when the amplitude is small. -/
theorem vertical {w z k m M : ℝ} (nz : 0 < w^2+z^2)
    (lo : m ≤ 1) (lk : m ≤ k) (hi : 1 ≤ M) (hk : k ≤ M) :
    (w*w-z*(-k*z))/(w^2+z^2) ∈ Icc m M := by
  constructor
  · rw [le_div_iff₀ nz]
    nlinarith [mul_le_mul_of_nonneg_right lo (sq_nonneg w),
      mul_le_mul_of_nonneg_right lk (sq_nonneg z)]
  · rw [div_le_iff₀ nz]
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg w),
      mul_le_mul_of_nonneg_right hk (sq_nonneg z)]

/-- `q` is measured along the physical variation before adding any
multiple of the flow. `c` is the conserved angular row after retiming. -/
def energy (q : ℝ → ℝ) (h c t : ℝ) : ℝ :=
  (∫ r in (0:ℝ)..t+h, q r) - (∫ r in (0:ℝ)..t, q r) + c^2

theorem slide {q τ : ℝ → ℝ} (hq : Continuous q) (h c : ℝ) {s a : ℝ}
    (dτ : HasDerivAt τ a s) :
    HasDerivAt (fun v => energy q h c (τ v)) ((q (τ s+h)-q (τ s))*a) s := by
  have prim (t : ℝ) : HasDerivAt (fun u => ∫ r in (0:ℝ)..u, q r) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  rw [sub_mul]
  exact (((prim (τ s+h)).comp s (dτ.add_const h)).sub
    ((prim (τ s)).comp s dτ)).add_const _

/-- Compare both endpoints with the maximum. Only a short physical
step defect is required, not a defect for any variable-duration map. -/
theorem comparison {q τ a : ℝ → ℝ} {h c T A δ : ℝ}
    (hq : Continuous q) (time : 0 ≤ T) (hd : 0 ≤ δ) (room : δ*A*T ≤ 1/2)
    (dτ : ∀ s ∈ Icc 0 T, HasDerivAt τ (a s) s)
    (speed : ∀ s ∈ Icc 0 T, |a s| ≤ A)
    (pos : ∀ s ∈ Icc 0 T, 0 ≤ energy q h c (τ s))
    (step : ∀ s ∈ Icc 0 T, |q (τ s+h)-q (τ s)| ≤ δ * energy q h c (τ s)) :
    energy q h c (τ T) ≤ 2 * energy q h c (τ 0) ∧
    energy q h c (τ 0) ≤ 2 * energy q h c (τ T) := by
  let f := fun s => energy q h c (τ s)
  have df (s) (hs : s ∈ Icc 0 T) := slide hq h c (dτ s hs)
  have cont : ContinuousOn f (Icc 0 T) :=
    fun s hs => (df s hs).continuousAt.continuousWithinAt
  have l : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,time⟩
  have r : T ∈ Icc 0 T := ⟨time,le_rfl⟩
  obtain ⟨u,hu,top⟩ := isCompact_Icc.exists_isMaxOn ⟨0,l⟩ cont
  have pu : 0 ≤ f u := pos u hu
  have ha := (abs_nonneg _).trans (speed u hu)
  have bound (s) (hs : s ∈ Icc 0 T) :
      ‖(q (τ s+h)-q (τ s))*a s‖ ≤ δ*f u*A := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((step s hs).trans (mul_le_mul_of_nonneg_left (top hs) hd))
      (speed s hs) (abs_nonneg _) (mul_nonneg hd pu)
  have near (s) (hs : s ∈ Icc 0 T) : f u ≤ 2 * f s := by
    have b := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (fun v hv => (df v hv).hasDerivWithinAt) bound hs hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at b
    have dist : |u-s| ≤ T := abs_le.mpr ⟨by linarith [hu.1,hs.2],by linarith [hu.2,hs.1]⟩
    have d := b.trans (mul_le_mul_of_nonneg_left dist (by positivity))
    linarith [le_abs_self (f u-f s),mul_le_mul_of_nonneg_right room pu]
  exact ⟨(top r).trans (near 0 l),(top l).trans (near T r)⟩

/-- Differentiate the two endpoints with the same moving start. The
clock duration is fixed for `w`, and the physical duration for `u`.
One scalar derivative `d` of elapsed time measures their discrepancy. -/
theorem shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {R : ℝ → ℝ} {s d : ℝ}
    {B : ℝ × ℝ →L[ℝ] E} {u w : E} (row₀ : E →L[ℝ] ℝ)
    (df : HasFDerivAt F B (s,R s)) (dr : HasDerivAt R d s)
    (fixed : HasDerivAt (fun z => F (z,R s)) u s)
    (moving : HasDerivAt (fun z => F (z,R z)) w s)
    (unit : row₀ (B (0,1)) ≠ 0) :
    w = u + d • B (0,1) ∧ d = (row₀ w - row₀ u) / row₀ (B (0,1)) := by
  have a : u = B (1,0) := fixed.unique (df.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (R s))))
  have b : w = B (1,d) :=
    moving.unique (df.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk dr))
  have e : w = u + d • B (0,1) := by
    rw [a,b,← map_smul,← map_add]
    simp
  refine ⟨e,(eq_div_iff unit).mpr ?_⟩
  rw [e,map_add,map_smul,smul_eq_mul]
  ring

/-- Use an approximate prefix. A tie is resolved to the left; the
invariant permits a missed root at either end by the prefix tolerance. -/
def pick (g : ℝ → ℝ) (t : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, l, _ => l
  | n+1, l, r =>
    let m := (l+r)/2
    if g m < t then pick g t n m r else pick g t n l m

theorem invert {g f : ℝ → ℝ} {t e L H : ℝ} (n : ℕ)
    (hh : 0 ≤ H) (lo : f 0 ≤ t) (hi : t ≤ f H) (he : 0 ≤ e) (hl : 0 ≤ L)
    (err : ∀ x ∈ Icc 0 H, |g x - f x| ≤ e)
    (lip : ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H, f y - f x ≤ L*|y-x|) :
    pick g t n 0 H ∈ Icc 0 H ∧ |f (pick g t n 0 H) - t| ≤ e + L*H/2^n := by
  suffices aux : ∀ (l r : ℝ), 0 ≤ l → l ≤ r → r ≤ H → f l ≤ t+e → t-e ≤ f r →
      pick g t n l r ∈ Icc 0 H ∧ |f (pick g t n l r) - t| ≤ e + L*(r-l)/2^n by
    simpa using aux 0 H le_rfl hh le_rfl (by linarith) (by linarith)
  induction n with
  | zero =>
    intro l r a b c d h
    have left : l ∈ Icc 0 H := ⟨a,b.trans c⟩
    have w := lip l left r ⟨a.trans b,c⟩
    rw [abs_of_nonneg (sub_nonneg.mpr b)] at w
    simp only [pick,pow_zero,div_one]
    exact ⟨left,abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hl (sub_nonneg.mpr b)]⟩⟩
  | succ n ih =>
    intro l r a b c d h
    have w := abs_le.mp (err ((l+r)/2) ⟨by linarith,by linarith⟩)
    rw [pick]
    split
    · convert ih ((l+r)/2) r (by linarith) (by linarith) c (by linarith) h using 2
      ring
    · convert ih l ((l+r)/2) a (by linarith) (by linarith) d (by linarith) using 2
      ring

end ThreeBody.SectionClock
