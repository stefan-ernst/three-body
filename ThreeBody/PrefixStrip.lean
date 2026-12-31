module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-248. Prefix control on a real arc forces a bound on the
derivative at its center. No bounds on long linear products enter. -/
@[expose] public noncomputable section
namespace ThreeBody.PrefixStrip
open Metric Complex.HadamardThreeLines Set Filter
open scoped Topology

/-- Contact can be described locally by the vanishing of the product
of the analytic critical values. A single ordinary member suffices. -/
theorem ordinary (bad : Set ℝ) (pin : 0 ∉ bad)
    (chart : ∀ x : ℝ, ∃ U : Set ℝ, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f U ∧ ∀ y ∈ U, y ∈ bad ↔ f y = 0) :
    Dense badᶜ := by
  have closed : IsClosed (interior bad) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨U,hxU,op,conn,f,hf,eq⟩ := chart x
    obtain ⟨y,hy,hb⟩ := mem_closure_iff_nhds.mp hx U (op.mem_nhds hxU)
    have vanish : f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [op.mem_nhds hy, isOpen_interior.mem_nhds hb] with z hz h
      exact (eq z hz).mp (interior_subset h)
    have all := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hy vanish
    exact interior_maximal (fun z hz => (eq z hz).mpr (all hz)) op hxU
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra ne
  have full := IsClopen.eq_univ ⟨closed,isOpen_interior⟩ (nonempty_iff_ne_empty.mpr ne)
  exact pin (interior_subset (show (0:ℝ) ∈ interior bad by rw [full]; trivial))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def OnStrip (f : ℂ → E) (r M : ℝ) : Prop :=
  ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M

private theorem side {f : ℂ → E} {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (outer : OnStrip f r (Real.exp 1))
    (axis : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ Real.exp (-h))
    {z : ℂ} (hz : 0 ≤ z.re) (small : z.re ≤ r * (h / (h+1))) : ‖f z‖ ≤ 1 := by
  have edge (w) (hw : w ∈ verticalClosedStrip 0 r) :=
    outer w (by rw [abs_of_nonneg hw.1]; exact hw.2)
  have sub : closure (verticalStrip 0 r) ⊆ verticalClosedStrip 0 r :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
  have hol : DiffContOnCl ℂ f (verticalStrip 0 r) :=
    ⟨fun w hw => (edge w (sub (subset_closure hw))).1.differentiableWithinAt,
      fun w hw => (edge w (sub hw)).1.continuousAt.continuousWithinAt⟩
  have bounded : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 r) := by
    refine ⟨Real.exp 1,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (edge w hw).2
  have le : z.re ≤ r := small.trans (mul_le_of_le_one_right hr.le
    ((div_le_one (by positivity)).mpr (by linarith)))
  apply (norm_le_interp_of_mem_verticalClosedStrip' (a := Real.exp (-h)) (b := Real.exp 1)
    hr (z := z) ⟨hz,le⟩ hol bounded (fun w hw => axis w hw)
    (fun w hw => (edge w ⟨hr.le.trans (show w.re = r from hw).ge,le_of_eq hw⟩).2)).trans
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_one_iff]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at small
  simp only [sub_zero]
  field_simp
  linarith

theorem shrink {f : ℂ → E} {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (outer : OnStrip f r (Real.exp 1))
    (axis : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ Real.exp (-h)) :
    OnStrip f (r * (h / (h+1))) 1 := by
  intro z hz
  have le := hz.trans (mul_le_of_le_one_right hr.le
    ((div_le_one (by positivity)).mpr (by linarith)))
  refine ⟨(outer z le).1,?_⟩
  rcases le_total 0 z.re with pos|neg
  · exact side hr hh outer axis pos ((le_abs_self _).trans hz)
  have rev : OnStrip (fun w => f (-w)) r (Real.exp 1) := by
    intro w hw
    have a := outer (-w) (by simpa using hw)
    exact ⟨a.1.comp w (by fun_prop),a.2⟩
  simpa using side hr hh rev (fun w hw => axis (-w) (by simp [hw]))
    (z := -z) (by simpa) (by simpa using (neg_le_abs _).trans hz)

/-- Normalize the difference by the safe complex step radius.
The extension at the next step is only required on the current strip. -/
theorem derivative (f : ℕ → ℂ → E) (n : ℕ) {h : ℝ} (hh : 0 < h)
    (start : OnStrip (f 0) 1 1)
    (step : ∀ i < n, ∀ r : ℝ, 0 < r → OnStrip (f i) r 1 →
      OnStrip (f (i+1)) r (Real.exp 1))
    (axis : ∀ i < n, ∀ z : ℂ, z.re = 0 → ‖f (i+1) z‖ ≤ Real.exp (-h))
    (center : f n 0 = 0) :
    ‖deriv (f n) 0‖ ≤ Real.exp (n / h) := by
  let q := h / (h+1)
  have qp : 0 < q := by unfold q; positivity
  have bound (i : ℕ) (hi : i ≤ n) : OnStrip (f i) (q^i) 1 := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [pow_succ]
      exact shrink (by positivity) hh (step i hi _ (by positivity) (ih (by omega))) (axis i hi)
  have atPoint (z : ℂ) (hz : z ∈ ball (0:ℂ) (q^n)) :=
    bound n le_rfl z ((Complex.abs_re_le_norm z).trans (by simpa using (mem_ball.mp hz).le))
  have hol : DifferentiableOn ℂ (f n) (ball 0 (q^n)) :=
    fun z hz => (atPoint z hz).1.differentiableWithinAt
  have maps : MapsTo (f n) (ball 0 (q^n)) (closedBall (f n 0) 1) := by
    intro z hz
    rw [mem_closedBall,center,dist_zero_right]
    exact (atPoint z hz).2
  apply (Complex.norm_deriv_le_div_of_mapsTo_ball hol maps (by positivity)).trans
  rw [one_div, ← inv_pow, show (n:ℝ)/h = n * (1/h) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show q⁻¹ = 1/h+1 by unfold q; rw [inv_div]; field_simp; ring]
  exact Real.add_one_le_exp _

/-- Match at physical sections first. Errors in successive regular
durations add, even when the central duration is very long. -/
theorem drift (s t : ℕ → ℝ) (n : ℕ) (ε : ℝ) (start : s 0 = t 0)
    (leg : ∀ i < n, |(s (i+1) - s i) - (t (i+1) - t i)| ≤ ε) :
    |s n - t n| ≤ n * ε := by
  induction n with
  | zero => simp [start]
  | succ i ih =>
    have prev := ih (fun j hj => leg j (by omega))
    rw [show s (i+1) - t (i+1) =
      (s i - t i) + ((s (i+1) - s i) - (t (i+1) - t i)) by ring]
    apply (abs_add_le _ _).trans
    push_cast
    linarith [leg i (by omega)]

/-- In coordinates split by the integrals, pull back just the
tangent component. The normal component is constant. -/
theorem shear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (A B L : ℕ → V →L[ℝ] V) (y kick : ℕ → V)
    {M K : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K)
    (init : A 0 = ContinuousLinearMap.id ℝ V)
    (inverse : ∀ i ≤ n, ∀ v, A i (B i v) = v)
    (prop : ∀ i < n, ∀ v, A (i+1) v = L i (A i v))
    (split : ∀ i < n, y (i+1) = L i (y i) + kick i)
    (gain : ‖A n‖ ≤ M) (back : ∀ i ≤ n, ‖B i‖ ≤ K * M^7)
    (forcing : ∀ i < n, ‖kick i‖ ≤ K) :
    ‖y n‖ ≤ M * (‖y 0‖ + n * (K * M^7 * K)) := by
  have pull (i : ℕ) (hi : i ≤ n) :
      ∃ v, A i v = y i ∧ ‖v‖ ≤ ‖y 0‖ + i * (K * M^7 * K) := by
    induction i with
    | zero => exact ⟨y 0, by simp [init], by simp⟩
    | succ i ih =>
      obtain ⟨v,hv,bound⟩ := ih (by omega)
      refine ⟨v + B (i+1) (kick i),?_,?_⟩
      · rw [map_add, inverse _ hi, prop i hi, hv, split i hi]
      have h := ((B (i+1)).le_opNorm (kick i)).trans
        (mul_le_mul (back _ hi) (forcing i hi) (norm_nonneg _) (by positivity))
      apply (norm_add_le _ _).trans
      push_cast
      linarith
  obtain ⟨v,hv,bound⟩ := pull n le_rfl
  rw [← hv]
  exact ((A n).le_opNorm v).trans (mul_le_mul gain bound (norm_nonneg _) hm)

end ThreeBody.PrefixStrip
