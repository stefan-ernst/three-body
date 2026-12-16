module

public import ThreeBody.PolynomialReadout
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded perturbation can destroy convergence of the increments, but
their averages still tend to zero by telescoping. Use this larger invariant
subspace in the same finite-dimensional argument as for exact prediction. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Prediction
open Filter Topology Finset

private def mean (f : Signal) (b n : ℕ) := (n : ℝ)⁻¹ * ∑ k ∈ range n, f (k+b)

private def zeroMean : Submodule ℝ Signal where
  carrier := {f | ∀ b, Tendsto (mean f b) atTop (𝓝 0)}
  zero_mem' := fun _ => tendsto_const_nhds.congr fun _ => by simp [mean]
  add_mem' := by
    intro f g hf hg b
    have lim := (hf b).add (hg b)
    rw [add_zero] at lim
    exact lim.congr fun n => by simp [mean, sum_add_distrib, mul_add]
  smul_mem' := by
    intro c f hf b
    have lim := (hf b).const_mul c
    rw [mul_zero] at lim
    exact lim.congr fun n => by simp [mean, ← mul_sum, mul_left_comm]

private theorem mean_closed (f : Signal) (hf : f ∈ zeroMean) : diff f ∈ zeroMean := by
  have shift : (fun k => f (k+1)) ∈ zeroMean := by
    intro b
    exact (hf (b+1)).congr fun n => by simp [mean, Nat.add_assoc]
  exact zeroMean.sub_mem shift hf

private theorem mean_ker (f : Signal) (hf : f ∈ zeroMean) (h : diff f = 0) : f = 0 := by
  have lim : Tendsto (fun n => f (n+0)) atTop (𝓝 (f 0)) :=
    tendsto_const_nhds.congr fun n => (constant_of_diff_zero h (n+0)).symm
  have eq := tendsto_nhds_unique lim.cesaro (hf 0)
  exact funext fun n => (constant_of_diff_zero h n).trans eq

private theorem mean_not_top {f : Signal} (hf : f ∈ zeroMean) (hu : Tendsto f atTop atTop) :
    False := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hu.eventually (eventually_ge_atTop 1))
  have lim := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).cesaro
  apply one_pos.not_ge (le_of_tendsto_of_tendsto' lim (hf b) ?_)
  intro n
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hb (k+b) (Nat.le_add_left _ _))
    (by positivity)

variable {f g : Signal} {C : ℝ}

-- The mean difference is the change between the endpoints divided by n.
private theorem mean_diff (h : ∀ k, |f k| ≤ C) : diff f ∈ zeroMean := by
  intro b
  have eq (n : ℕ) : mean (diff f) b n = (f (n+b) - f b) / n := by
    have tel := sum_range_sub (fun k => f (k+b)) n
    simp only [Nat.add_right_comm _ 1 b, zero_add] at tel
    simp [mean, diff, tel, div_eq_inv_mul]
  have hb (n : ℕ) := abs_le.mp ((abs_sub (f (n+b)) (f b)).trans (add_le_add (h _) (h _)))
  have lim (a : ℝ) := (tendsto_const_nhds (x := a)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((lim (-(C+C))).squeeze (f := fun n => (f (n+b) - f b) / n) (lim (C+C))
    (fun n => div_le_div_of_nonneg_right (hb n).1 (by positivity))
    (fun n => div_le_div_of_nonneg_right (hb n).2 (by positivity))).congr fun n => (eq n).symm

theorem SlowEscape.unbounded_error (hf : SlowEscape f) (hg : FiniteShifts g) (C : ℝ) :
    ∃ k, C < |g k - f k| := by
  by_contra! h
  have he := mean_diff (f := g - f) h
  have hd : diff f ∈ zeroMean := fun b => (hf.2.comp (tendsto_add_atTop_nat b)).cesaro
  rw [map_sub] at he
  have dg : diff g ∈ zeroMean := by simpa using zeroMean.add_mem he hd
  obtain ⟨c, hc⟩ := hg.antidifference zeroMean mean_closed mean_ker dg
  apply mean_not_top hc
  apply tendsto_atTop_mono _ (hf.1.atTop_add (tendsto_const_nhds (x := -C-c)))
  intro k
  have := (abs_le.mp (h k)).1
  linarith

theorem SlowEscape.unbounded_error_of_diff (hf : SlowEscape (diff f)) (hg : FiniteShifts g)
    (C : ℝ) : ∃ k, C < |g k - f k| := by
  by_contra! h
  obtain ⟨k, hk⟩ := hf.unbounded_error hg.difference (C+C)
  apply hk.not_ge
  rw [show diff g k - diff f k = (g (k+1) - f (k+1)) - (g k - f k) by
    simp [diff]; ring]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

end ThreeBody.Prediction

namespace ThreeBody.Parabolic
open Prediction

/-- For every fixed polynomial readout and every absolute tolerance there
is a violating sample. The two violations need not occur at the same time. -/
theorem unbounded_error {m : Body → ℝ} (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 < δ)
    {g : Signal} (hg : g ∈ polynomialOutputs δ) (C : ℝ) :
    (∃ k : ℕ, C < |g k - side m (k * δ)|) ∧
    (∃ k : ℕ, C < |g k - side m (k * δ) ^ 2|) :=
  ⟨(distance_escape hm hδ).unbounded_error (finite_of_polynomial hδ hg) C,
   (square_diff_escape hm hδ).unbounded_error_of_diff (finite_of_polynomial hδ hg) C⟩

end ThreeBody.Parabolic
