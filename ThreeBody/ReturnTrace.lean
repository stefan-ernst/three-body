module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-83. Weighted occupation, exceptional sets on a section, and the
conditional discovery rate for a growing minimum number of returns. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ReturnTrace
open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- At one offset modulo the sampling interval, use the ordinary domains
at each sample separately. A stopped trajectory contributes zero later. -/
theorem occupation {pieces : ℕ → Set X} {g : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hm : ∀ i, MeasurableSet (pieces i))
    (hd : Pairwise fun i j => Disjoint (pieces i) (pieces j))
    (hg : ∀ i, AEMeasurable (g i) μ)
    (transport : ∀ i, ∫⁻ x, g i x ∂μ = ∫⁻ x in pieces i, f x ∂μ) :
    ∫⁻ x, ∑' i, g i x ∂μ ≤ ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum hg]
  simp_rw [transport]
  rw [← lintegral_iUnion hm hd]
  exact setLIntegral_le_lintegral _ _

/-- In section coordinates subtract the graph from the energy. If each
fixed finite cover eventually succeeds over its entire thin strip, only
the decreasing residual on the graph can cost leading-order volume. -/
theorem strip {bad : ℕ → Set (X × ℝ)} {H : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hH : ∀ n, 0 < H n)
    {E : ℕ → Set X} (hm : ∀ j, MeasurableSet (E j))
    (dec : Antitone E) (fin : μ (E 0) ≠ ⊤) (null : μ (⋂ j, E j) = 0)
    (cover : ∀ j, ∀ᶠ n in atTop, bad n ⊆ E j ×ˢ Icc (-(C/H n)) (C/H n)) :
    Tendsto (fun n => H n * (μ.prod volume).real (bad n)) atTop (𝓝 0) := by
  have lim := tendsto_measure_iInter_atTop (fun j => (hm j).nullMeasurableSet)
    dec ⟨0,fin⟩
  rw [null] at lim
  have lr : Tendsto (fun j => μ.real (E j)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (lr.eventually (gt_mem_nhds
    (by positivity : 0 < ε / (2*C)))).exists
  filter_upwards [cover j] with n hn
  have pos := hH n
  have r : 0 < C/H n := by positivity
  have finite : μ (E j) ≠ ⊤ := measure_ne_top_of_subset (dec (Nat.zero_le j)) fin
  have m := measureReal_mono (μ := μ.prod volume) hn (by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top finite ENNReal.ofReal_ne_top)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg pos.le measureReal_nonneg)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left m pos.le)
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  change μ.real (E j) < ε / (2*C) at hj
  convert (lt_div_iff₀ (by positivity)).mp hj using 1
  unfold Measure.real
  field_simp
  ring

/-- No rate in the section exhaustion is presumed. For each fixed count
the scaled survivor mass is bounded below and the scaled missed mass
tends to zero. One monotone count schedule works for every smaller
minimum as well. Index the minima from zero (one return). -/
theorem staircase {A G : ℕ → ℕ → ℝ}
    (lower : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ A n j)
    (miss : ∀ j, Tendsto (fun n => A n j - G n j) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      ∀ᶠ n in atTop, ∀ j ≤ k n, 0 < A n j ∧
        1 - 1 / ((k n : ℝ) + 1) ≤ G n j / A n j := by
  classical
  let ok (m n : ℕ) := ∀ j ≤ m, 0 < A n j ∧ 1 - 1 / ((m : ℝ) + 1) ≤ G n j / A n j
  have ready (m : ℕ) : ∃ b, ∀ n ≥ b, ok m n := by
    apply eventually_atTop.1
    change ∀ᶠ n in atTop, ∀ j ∈ Iic m, _
    apply (eventually_all_finite (finite_Iic m)).mpr
    intro j _
    obtain ⟨c,hc,h⟩ := lower j
    filter_upwards [h, (miss j).eventually (gt_mem_nhds
      (by positivity : 0 < 1 / ((m : ℝ) + 1) * c))] with n hn e
    have ha := hc.trans_le hn
    refine ⟨ha, (le_div_iff₀ ha).mpr ?_⟩
    change A n j - G n j < _ at e
    linarith [mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))]
  choose b hb using ready
  let k (n : ℕ) := Nat.findGreatest (fun m => b m ≤ n) n
  refine ⟨k, fun _ _ h => Nat.findGreatest_mono (fun _ e => e.trans h) h,
    tendsto_atTop.2 (fun m => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (b m)] with n h e
    exact Nat.le_findGreatest h e
  · filter_upwards [eventually_ge_atTop (b 0)] with n h
    exact hb (k n) n (Nat.findGreatest_spec (P := fun m => b m ≤ n) (Nat.zero_le n) h)

end ThreeBody.ReturnTrace
