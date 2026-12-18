module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-136. Simultaneous recovery of a shape and its clocks.
The inverse gains two angular derivatives off the first harmonic.
The disk estimate applies to a preconditioned analytic equation. -/
@[expose] public noncomputable section
namespace ThreeBody.LockedClock
open Metric Set
open scoped NNReal

theorem pair (n : ℝ) (hn : 2 ≤ n) (f g : ℂ) :
    ∃ x y : ℂ, ((1+n)^2+1/2 : ℝ) * x + 3/2*y = f ∧
      3/2*x + ((1-n)^2+1/2 : ℝ) * y = g ∧
      n^2 * (‖x‖+‖y‖) ≤ 4*(‖f‖+‖g‖) := by
  let a := (1+n)^2+1/2
  let b := (1-n)^2+1/2
  let d := n^2*(n^2-1)
  have hd : 0 < d := mul_pos (by nlinarith) (by nlinarith)
  have ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have det : (a : ℂ)*b - (3/2:ℂ)^2 = d := by
    unfold a b d
    push_cast
    ring
  refine ⟨(b*f-3/2*g)/d, (a*g-3/2*f)/d, ?_, ?_, ?_⟩
  · change (a : ℂ) * _ + _ = _
    field_simp
    linear_combination 4*f * det
  · change _ + (b : ℂ) * _ = _
    field_simp
    linear_combination 4*g * det
  have est (c : ℝ) (hc : 0 ≤ c) (u v : ℂ) :
      ‖(c*u-3/2*v)/d‖ ≤ (c*‖u‖+3/2*‖v‖)/d := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    apply (norm_sub_le ..).trans
    norm_num [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have ca : a+3/2 ≤ 4*(n^2-1) := by unfold a; nlinarith
  have cb : b+3/2 ≤ 4*(n^2-1) := by unfold b; nlinarith
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (est b (by unfold b; positivity) f g)
    (est a (by unfold a; positivity) g f)) (sq_nonneg n)).trans ?_
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ hd]
  unfold d
  rw [show 4*(‖f‖+‖g‖)*(n^2*(n^2-1)) = n^2*(4*(n^2-1)*(‖f‖+‖g‖)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right ca (norm_nonneg g),
    mul_le_mul_of_nonneg_right cb (norm_nonneg f)]

/-- Shrink twice: quadratic vanishing on the large ball, then
ordinary Schwarz on a ball centered at each possible iterate. -/
theorem disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ × E → E} (hol : DifferentiableOn ℂ F (ball 0 (1/8)))
    (bd : ∀ z ∈ ball 0 (1/8), ‖F z‖ ≤ 16)
    (zero : F 0 = 0) (flat : HasFDerivAt F (0 : ℂ × E →L[ℂ] E) 0)
    {q : ℂ} (small : ‖q‖ ≤ 1/262144) :
    ∃! x : E, ‖x‖ ≤ 1/262144 ∧ F (q,x) = x := by
  let r : ℝ := 1/262144
  have pos : 0 < r := by norm_num [r]
  have shrink (z : ℂ × E) (hz : ‖z‖ ≤ 4*r) : ‖F z‖ ≤ r/16 := by
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      (n := 1) (R₂ := 16) (z := z) hol
      (by intro w hw; simpa [zero,mem_closedBall] using bd w hw)
      (by simpa using flat.isLittleO.norm_right)
      (by rw [mem_ball,dist_zero_right]; exact hz.trans_lt (by norm_num [r]))
    rw [zero,dist_zero_right,dist_zero_right] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 1/8)) 2)
      (by norm_num : (0:ℝ) ≤ 16)).trans ?_)
    norm_num [r]
  let f := fun x => F (q,x)
  let s := closedBall (0 : E) r
  have bound (x : E) (hx : ‖x‖ ≤ 4*r) : ‖f x‖ ≤ r/16 :=
    shrink _ (by rw [Prod.norm_def]; exact max_le (small.trans (by linarith : r ≤ 4*r)) hx)
  have inside (x : E) (hx : x ∈ s) : ‖x‖ ≤ r := by simpa [s,mem_closedBall] using hx
  have self : MapsTo f s s := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (bound x (by linarith [inside x hx])).trans (by linarith)
  have lip (x y : E) (hx : x ∈ s) (hy : y ∈ s) :
      dist (f x) (f y) ≤ 1/2 * dist x y := by
    have near (z : E) (hz : z ∈ ball y (3*r)) : ‖z‖ ≤ 4*r := by
      rw [mem_ball] at hz
      have tri := dist_triangle z y 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith [inside y hy]
    have h : DifferentiableOn ℂ f (ball y (3*r)) := by
      apply hol.comp (g := F) (f := fun z : E => (q,z)) (by fun_prop)
      intro z hz
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      exact (max_le (small.trans (by linarith : r ≤ 4*r)) (near z hz)).trans_lt
        (by norm_num [r])
    have step := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := r/8) (z := x) h
      (by
        intro z hz
        rw [mem_closedBall,dist_eq_norm_sub]
        apply (norm_sub_le ..).trans
        linarith [bound z (near z hz), bound y (by linarith [inside y hy])])
      (by rw [mem_ball,dist_eq_norm_sub]; linarith [norm_sub_le x y,inside x hx,inside y hy])
    exact step.trans (mul_le_mul_of_nonneg_right (by norm_num [r]) dist_nonneg)
  have cont : ContractingWith (1/2 : ℝ≥0) (self.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simpa using lip x y x.property y.property
  obtain ⟨x,hx,fix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete self cont (mem_closedBall_self pos.le) (edist_ne_top _ _)
  refine ⟨x, ⟨inside x hx,fix⟩, ?_⟩
  rintro y ⟨hy,ey⟩
  have h := lip y x (by simpa [s,r,mem_closedBall] using hy) hx
  rw [show f y = y from ey, show f x = x from fix] at h
  exact dist_le_zero.mp (by linarith)

end ThreeBody.LockedClock
