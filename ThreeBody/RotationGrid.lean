module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-128. Transfer from open-set sampling and a bounded second moment
to one set of launches for all dates. The coincidence-lattice bound on
the rotational average and the local Newtonian transfer are external. -/

@[expose] public section
noncomputable section
namespace ThreeBody.RotationGrid
open MeasureTheory Filter Set

section Shells

/-- Geometric summation without a factor for the number of aspect ratios. -/
theorem thin (n : ℕ) : ∑ i ∈ Finset.range n, ((1:ℝ)/2)^i ≤ 2 := by
  suffices h : ∑ i ∈ Finset.range n, ((1:ℝ)/2)^i + 2*((1:ℝ)/2)^n = 2 by
    linarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- `K` is the length scale and `t` the relative transverse width.
The count for ranks two and three is deliberately weakened to a common
envelope. The small cap in the third rotation coordinate costs `1/t`. -/
theorem shell {K N C line : ℝ} {other : ℕ → ℝ} {n : ℕ}
    (hk : 1 ≤ K) (hn : K^3 ≤ N) (hc : 0 ≤ C)
    (rankOne : line ≤ C * K^6 / (N*K)^2)
    (higher : ∀ i < n, let t := ((1:ℝ)/2)^i
                       other i ≤ C * K^12 * t^3 / ((N*K)^3*t)) :
    line + ∑ i ∈ Finset.range n, other i ≤ 3*C*(K^3/N) := by
  have kp : 0 < K := by linarith
  have np : 0 < N := lt_of_lt_of_le (by positivity) hn
  have kl : K ≤ N := (le_self_pow₀ hk (by decide : (3:ℕ) ≠ 0)).trans hn
  have hl : line ≤ C*(K^3/N) := by
    refine rankOne.trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left kl hc]
  have hu : ∑ i ∈ Finset.range n, other i ≤ C*(K^3/N)*2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (thin n) (by positivity : 0 ≤ C*(K^3/N)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    refine (higher i (Finset.mem_range.mp hi)).trans ?_
    let t := ((1:ℝ)/2)^i
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change C*K^12*t^3 / ((N*K)^3*t) ≤ C*(K^3/N)*t
    have h : K^6*t ≤ N^2 := by
      rw [show K^6 = (K^3)^2 by ring]
      exact (mul_le_of_le_one_right (by positivity) ht').trans (by gcongr)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  linarith

/-- Bounded total at the critical cutoff, including the top octave. -/
theorem octaves {E : ℕ → ℝ} {N C : ℝ} {q : ℕ} (hc : 0 ≤ C)
    (cut : ((2:ℝ)^q)^3 ≤ N)
    (h : ∀ j ≤ q, E j ≤ 3*C*(((2:ℝ)^j)^3/N)) :
    ∑ j ∈ Finset.range (q+1), E j ≤ 6*C := by
  have np : 0 < N := lt_of_lt_of_le (by positivity) cut
  have aux (k : ℕ) (hk : k ≤ q) :
      ∑ j ∈ Finset.range (k+1), E j ≤ 6*C*(((2:ℝ)^k)^3/N) := by
    induction k with
    | zero =>
      rw [Nat.zero_add, Finset.sum_range_one]
      exact (h 0 hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have he := h (k+1) hk
      rw [show ((2:ℝ)^(k+1))^3/N = 8*((2^k)^3/N) by ring] at he ⊢
      linarith [ih (by omega), show 0 ≤ C*(((2:ℝ)^k)^3/N) by positivity]
  exact (aux q le_rfl).trans (mul_le_of_le_one_right (by positivity) ((div_le_one np).mpr cut))

end Shells

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [TopologicalSpace X] in
/-- Uniform integrability on the excess of an open cover. -/
theorem excess {f : X → ℝ} {t : Set X} {C a ε : ℝ}
    (hf : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ)
    (moment : ∫ x, f x ^ 2 ∂μ ≤ C) (ha : 0 < a)
    (large : C < ε * a) (small : μ.real t < ε / a) :
    ∫ x in t, f x ∂μ < ε := by
  have h := integral_mono (μ := μ.restrict t)
    (hf.integrableOn.const_mul (2*a))
    ((integrable_const (a^2)).add hs.integrableOn)
    (show ∀ x, 2*a*f x ≤ a^2 + f x^2 from fun x => by nlinarith [sq_nonneg (a-f x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_const _) hs.integrableOn,
    setIntegral_const, smul_eq_mul] at h
  have hsq := (setIntegral_le_integral (s := t) hs
    (Eventually.of_forall fun x => sq_nonneg (f x))).trans moment
  have ht := mul_lt_mul_of_pos_right ((lt_div_iff₀ ha).mp small) ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*a by positivity)
  linarith

/-- Only open neighbourhoods are tested by the Riemann sums. The actual
witness set may have empty interior. -/
theorem capture [Measure.OuterRegular μ] {S : Set X} (hS : MeasurableSet S)
    {F : ℕ → X → ℝ} {C b : ℝ} (hc : 0 ≤ C) (hb : b < μ.real S)
    (sample : ∀ U : Set X, S ⊆ U → IsOpen U → ∀ d < μ.real S,
      ∀ᶠ B in atTop, d < ∫ x in U, F B x ∂μ)
    (moment : ∀ᶠ B in atTop, Integrable (F B) μ ∧
      Integrable (fun x => F B x ^ 2) μ ∧ ∫ x, F B x ^ 2 ∂μ ≤ C) :
    ∀ᶠ B in atTop, b < ∫ x in S, F B x ∂μ := by
  let ε := (μ.real S - b)/2
  have he : 0 < ε := by unfold ε; linarith
  let a := (C+1)/ε
  have ha : 0 < a := by unfold a; positivity
  have large : C < ε * a := by unfold a; field_simp; linarith
  obtain ⟨U, sub, op, _, hu⟩ := hS.exists_isOpen_sdiff_lt (measure_ne_top μ S)
    (ENNReal.ofReal_pos.mpr (show 0 < ε / a by positivity)).ne'
  have small : μ.real (U \ S) < ε / a := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ ε/a by positivity)]
      using ENNReal.toReal_lt_toReal (measure_ne_top μ (U \ S)) ENNReal.ofReal_ne_top |>.mpr hu
  filter_upwards [moment, sample U sub op (b+ε) (by unfold ε; linarith)] with B hm h
  have gap := excess hm.1 hm.2.1 hm.2.2 ha large small
  rw [setIntegral_sdiff hS hm.1.integrableOn sub] at gap
  linarith

omit [TopologicalSpace X] [IsFiniteMeasure μ] in
/-- A row can contribute at most one mesh volume, irrespective of how
many rotations and witnesses use it. -/
theorem rows {Y : Type*} {G : Finset Y} {w : Y → X → ℝ} {S : Set X}
    {b v : ℝ}
    (mass : b < ∫ x in S, ∑ g ∈ G, w g x ∂μ)
    (row : ∀ g ∈ G, Integrable (w g) μ ∧ (∀ x, 0 ≤ w g x) ∧ ∫ x, w g x ∂μ ≤ v) :
    ∃ A : Finset Y, A ⊆ G ∧ b < A.card * v ∧ ∀ g ∈ A, ∃ x ∈ S, 0 < w g x := by
  classical
  let A := G.filter fun g => ∃ x ∈ S, 0 < w g x
  refine ⟨A, Finset.filter_subset _ _, mass.trans_le ?_, fun g hg =>
    (Finset.mem_filter.mp hg).2⟩
  rw [integral_finsetSum _ (fun g hg => (row g hg).1.integrableOn)]
  have eq : ∑ g ∈ A, ∫ x in S, w g x ∂μ = ∑ g ∈ G, ∫ x in S, w g x ∂μ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g hg off
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact le_antisymm (not_lt.mp fun h => off (Finset.mem_filter.mpr
      ⟨hg, x, hx, h⟩)) ((row g hg).2.1 x)
  rw [← eq, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro g hg
  obtain ⟨hi, hp, hv⟩ := row g (Finset.mem_filter.mp hg).1
  exact (setIntegral_le_integral hi (Eventually.of_forall hp)).trans hv

/-- A proximity exponent `l/k` gives a date exponent `l/(km)`.
Use integer powers for both R22 (4/3) and R22a (3/2). -/
theorem radius {d a H N : ℝ} {m k l : ℕ} (hk : k ≠ 0) (ha : 0 < a) (lo : 1 ≤ H)
    (near : d^k * N^l ≤ 1) (hi : (1+Real.log H)^(k*m) ≤ a^k * N^l) :
    d * (1+Real.log H)^m ≤ a := by
  have hp : 0 < 1+Real.log H := by linarith [Real.log_nonneg lo]
  by_contra! bad
  have hd := lt_of_lt_of_le ha bad.le
  have dp : 0 < d := pos_of_mul_pos_left hd (by positivity)
  have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ d^k)
  rw [Nat.mul_comm k, pow_mul, ← mul_pow, mul_left_comm] at h
  exact (pow_lt_pow_left₀ bad ha.le hk).not_ge
    (h.trans (by simpa using mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ a^k)))

/-- `S` is the measured patch; `W` contains actual physical witnesses.
The support condition allows a different rotation at every incidence.
One subset works simultaneously for every eligible horizon. -/
theorem grid [Measure.OuterRegular μ] {k l : ℕ} (hk : k ≠ 0)
    {S : Set X} (hS : MeasurableSet S)
    {Y : Type*} [MetricSpace Y] {W : Set Y} {G : ℕ → Finset Y}
    {w : ℕ → Y → X → ℝ} {C b a : ℝ} {m : ℕ}
    (hc : 0 ≤ C) (hb : b < μ.real S) (ha : 0 < a)
    (sample : ∀ U : Set X, S ⊆ U → IsOpen U → ∀ d < μ.real S,
      ∀ᶠ B in atTop, d < ∫ x in U, ∑ g ∈ G B, w B g x ∂μ)
    (moment : ∀ᶠ B in atTop,
      Integrable (fun x => (∑ g ∈ G B, w B g x)^2) μ ∧
      ∫ x, (∑ g ∈ G B, w B g x)^2 ∂μ ≤ C)
    (row : ∀ᶠ B in atTop, ∀ g ∈ G B, Integrable (w B g) μ ∧
      (∀ x, 0 ≤ w B g x) ∧ ∫ x, w B g x ∂μ ≤ 1/((2:ℝ)^B)^12)
    (support : ∀ᶠ B in atTop, ∀ g ∈ G B, ∀ x ∈ S, 0 < w B g x →
      ∃ z ∈ W, dist g z ^ k * ((2:ℝ)^B)^l ≤ 1)
    (Good : Y → ℝ → Prop)
    (localStep : ∀ z ∈ W, ∀ y H, 1 ≤ H →
      dist y z * (1+Real.log H)^m ≤ a → Good y H) :
    ∀ᶠ B in atTop, ∃ A : Finset Y, A ⊆ G B ∧ b*((2:ℝ)^B)^12 < A.card ∧
      ∀ g ∈ A, ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^(k*m) ≤ a^k*((2:ℝ)^B)^l → Good g H := by
  have mass := capture hS hc hb sample (by
    filter_upwards [moment, row] with B hm hr
    exact ⟨integrable_finsetSum _ (fun g hg => (hr g hg).1), hm⟩)
  filter_upwards [mass, row, support] with B hm hr hs
  obtain ⟨A, sub, size, hit⟩ := rows hm hr
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)] at size
  refine ⟨A, sub, size, fun g hg H lo hi => ?_⟩
  obtain ⟨x, hx, hw⟩ := hit g hg
  obtain ⟨z, hz, near⟩ := hs g (sub hg) x hx hw
  exact localStep z hz g H lo (radius hk ha lo near hi)

end ThreeBody.RotationGrid
