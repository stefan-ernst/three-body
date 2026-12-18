module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Sampling on real charts. A line through a real maximizer
is parametrized so that the imaginary axis stays in the real carrier.
Only the logarithm of the complex norm ratio enters the fill radius. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnSampling
open Metric Complex.HadamardThreeLines
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B r ε : ℝ} {f : ℂ → F}

theorem inside {z : ℂ} (hm : 0 < M) (hz : z ∈ verticalClosedStrip 0 1)
    (depth : B*z.re ≤ 1)
    (hol : DiffContOnCl ℂ f (verticalStrip 0 1))
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ M)
    (outer : ∀ w ∈ verticalClosedStrip 0 1, ‖f w‖ ≤ M * Real.exp B) :
    ‖f z‖ ≤ M * Real.exp 1 := by
  have bounded : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨M * Real.exp B,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact outer w hw
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hol bounded
    (a := Real.exp (Real.log M)) (b := Real.exp (Real.log M+B))
    (by rw [Real.exp_log hm]; exact realEdge)
    (by
      rw [Real.exp_add,Real.exp_log hm]
      exact fun w hw => outer w ⟨by rw [hw]; norm_num,hw.le⟩)
  apply h.trans
  conv_rhs => lhs; rw [← Real.exp_log hm]
  rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem disk (hm : 0 < M) (hb : 0 ≤ B) (hr : r ≤ 1) (scale : B*r ≤ 1)
    (hol : ∀ w : ℂ, |w.re| ≤ 1 → DifferentiableAt ℂ f w)
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ M)
    (outer : ∀ w : ℂ, |w.re| ≤ 1 → ‖f w‖ ≤ M * Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ M * Real.exp 1 := by
  have oneSide (g : ℂ → F) (x : ℂ)
      (diff : ∀ w ∈ verticalClosedStrip 0 1, DifferentiableAt ℂ g w)
      (left : ∀ w : ℂ, w.re = 0 → ‖g w‖ ≤ M)
      (right : ∀ w ∈ verticalClosedStrip 0 1, ‖g w‖ ≤ M * Real.exp B)
      (hx : ‖x‖ ≤ r) (pos : 0 ≤ x.re) : ‖g x‖ ≤ M * Real.exp 1 := by
    have le := (Complex.re_le_norm x).trans hx
    refine inside hm ⟨pos,le.trans hr⟩ ((mul_le_mul_of_nonneg_left le hb).trans scale)
      ?_ left right
    refine ⟨fun w hw => (diff w ⟨hw.1.le,hw.2.le⟩).differentiableWithinAt,?_⟩
    intro w hw
    have sub : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
      closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
    exact (diff w (sub hw)).continuousAt.continuousWithinAt
  have le (w) (hw : w ∈ verticalClosedStrip 0 1) : |w.re| ≤ 1 := by
    rw [abs_of_nonneg hw.1]
    exact hw.2
  rcases le_total 0 z.re with h|h
  · exact oneSide f z (fun w hw => hol w (le w hw)) realEdge
      (fun w hw => outer w (le w hw)) hz h
  · have rev := oneSide (fun w => f (-w)) (-z)
      (fun w hw => (hol (-w) (by simpa using le w hw)).comp w (by fun_prop))
      (fun w hw => realEdge (-w) (by simp [hw]))
      (fun w hw => outer (-w) (by simpa using le w hw))
      (by simpa using hz) (by simpa using h)
    simpa using rev

/-- If a maximizer sees a sample at relative distance `≤ r/8`,
the whole real maximum is at most twice the sampling error. -/
theorem norming {z : ℂ} (he : 0 < ε) (hb : 0 ≤ B)
    (pos : 0 < r) (hr : r ≤ 1) (scale : B*r ≤ 1)
    (hol : ∀ w : ℂ, |w.re| ≤ 1 → DifferentiableAt ℂ f w)
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ ‖f 0‖)
    (outer : ∀ w : ℂ, |w.re| ≤ 1 → ‖f w‖ ≤ ε * Real.exp B)
    (close : ‖z‖ ≤ r/8) (sample : ‖f z‖ ≤ ε) : ‖f 0‖ ≤ 2*ε := by
  by_contra! bad
  have hm : 0 < ‖f 0‖ := by linarith
  have d {u : ℂ} (hu : ‖u‖ ≤ r) := disk hm hb hr scale hol realEdge (fun w hw =>
    (outer w hw).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)) hu
  have mem (w : ℂ) (hw : w ∈ ball (0:ℂ) r) : ‖w‖ ≤ r := by
    simpa using (mem_ball.mp hw).le
  have diff : DifferentiableOn ℂ f (ball 0 r) := fun w hw =>
    (hol w ((Complex.abs_re_le_norm w).trans ((mem w hw).trans hr))).differentiableWithinAt
  have maps : Set.MapsTo f (ball 0 r) (closedBall (f 0) (4*‖f 0‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have exp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith [d (mem w hw),mul_le_mul_of_nonneg_left exp hm.le]
  have s := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff maps
    (z := z) (by rw [mem_ball,dist_zero_right]; linarith)
  rw [dist_zero_right,dist_comm,dist_eq_norm] at s
  have h := s.trans (mul_le_mul_of_nonneg_left close (by positivity))
  rw [show 4*‖f 0‖ / r * (r/8) = ‖f 0‖/2 by field_simp; norm_num] at h
  linarith [norm_le_norm_sub_add (f 0) (f z)]

/-- Cover an inverse image of the launch by a forward visit. The
resulting return works at *every* point, with just two powers of the
forward Lipschitz bound. No estimate on inverse iterates is assumed. -/
theorem uniform_return {X : Type*} [PseudoMetricSpace X] (S : X → X) (x : X)
    (N : ℕ) (onto : Function.Surjective S)
    (net : ∀ y, ∃ i ≤ N, dist (S^[i] x) y ≤ ε)
    (hb : 0 ≤ B)
    (lip : ∀ k ≤ N+N, ∀ u v, dist (S^[k] u) (S^[k] v) ≤ B*dist u v) :
    ∃ k, N ≤ k ∧ k ≤ N+N ∧ ∀ y, dist (S^[k] y) y ≤ (B+B^2+1)*ε := by
  obtain ⟨u,hu⟩ := onto.iterate N x
  obtain ⟨i,hi,near⟩ := net u
  let k := N+i
  have hk : k ≤ N+N := Nat.add_le_add_left hi _
  have ret : dist (S^[k] x) x ≤ B*ε := by
    rw [show k = N+i from rfl,Function.iterate_add_apply]
    have h := lip N (by omega) (S^[i] x) u
    rw [hu] at h
    exact h.trans (mul_le_mul_of_nonneg_left near hb)
  refine ⟨k,Nat.le_add_right _ _,hk,fun y => ?_⟩
  obtain ⟨j,hj,hy⟩ := net y
  have a := (lip k hk y (S^[j] x)).trans
    (mul_le_mul_of_nonneg_left (by rwa [dist_comm] : dist y (S^[j] x) ≤ ε) hb)
  have b := (lip j (by omega) (S^[k] x) x).trans (mul_le_mul_of_nonneg_left ret hb)
  rw [← Function.iterate_add_apply, Nat.add_comm j k, Function.iterate_add_apply] at b
  apply (dist_triangle _ (S^[k] (S^[j] x)) _).trans
  linarith [dist_triangle (S^[k] (S^[j] x)) (S^[j] x) y]

/-- Pullback averaging for a squared transverse length, including
its lower bound. The defect is a boundary term divided by the length. -/
theorem average (q : ℕ → ℝ) {N : ℕ} (hn : 0 < N) {a b : ℝ}
    (range : ∀ i ≤ N, a ≤ q i ∧ q i ≤ b) :
    let mean := fun j => (∑ i ∈ Finset.range N, q (i+j)) / N
    a ≤ mean 0 ∧ mean 0 ≤ b ∧ |mean 1 - mean 0| ≤ (b-a)/N := by
  dsimp only [Nat.add_zero]
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range N)
      (fun i hi => (range i (Finset.mem_range.mp hi).le).1)
  · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range N)
      (fun i hi => (range i (Finset.mem_range.mp hi).le).2)
  · rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_range_sub,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_le.mpr (by
      constructor <;> linarith [range 0 (Nat.zero_le _),range N le_rfl])) hp.le

end ThreeBody.ReturnSampling
