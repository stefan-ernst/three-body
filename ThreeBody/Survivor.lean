module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-81 / R18. Disjoint stopped-flow images, the time-tail exponent
and a Kepler clock comparison up to a common radial turning point. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Survivor
open Set MeasureTheory Finset

section Packing
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The transports need be defined correctly only on the survivors.
The backward exclusion is used for positive differences of sample indices. -/
theorem packing {A region : Set X} {F : ℕ → X → X} (N : ℕ)
    (finite : μ region ≠ ⊤)
    (inside : ∀ i < N, MapsTo (F i) A region)
    (meas : ∀ i < N, MeasurableSet (F i '' A))
    (vol : ∀ i < N, μ.real (F i '' A) = μ.real A)
    (back : ∀ i j, i < j → j < N → ∀ x ∈ A, ∀ y ∈ A, F i x ≠ F j y) :
    N * μ.real A ≤ μ.real region := by
  have sub (i) (hi : i ∈ range N) : F i '' A ⊆ region :=
    (inside i (mem_range.mp hi)).image_subset
  have dis : Set.PairwiseDisjoint (↑(range N) : Set ℕ) (fun i => F i '' A) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact back i j h (mem_range.mp hj) x hx y hy e.symm
    · exact back j i h (mem_range.mp hi) y hy x hx e
  have bound : μ.real (⋃ i ∈ range N, F i '' A) ≤ μ.real region :=
    measureReal_mono (iUnion₂_subset sub) finite
  rw [measureReal_biUnion_finset dis (fun i hi => meas i (mem_range.mp hi))
    (fun i hi => measure_ne_top_of_subset (sub i hi) finite)] at bound
  rw [sum_congr rfl (fun i hi => vol i (mem_range.mp hi))] at bound
  simpa using bound

/-- For `B³` samples the occupied region costs only `C B`. Matching
`c/B²` successful mass therefore gives a fixed conditional fraction. -/
theorem rates {B A G C c : ℝ} (hb : 0 < B) (hc : 0 < c) (hC : 0 < C)
    (pack : B^3*A ≤ C*B) (lower : c ≤ B^2*G) (sub : G ≤ A) :
    0 < A ∧ A ≤ C / B^2 ∧ c / C ≤ G / A := by
  have up : B^2*A ≤ C := by
    apply le_of_mul_le_mul_right _ hb
    convert pack using 1
    ring
  have pos : 0 < G := pos_of_mul_pos_right (hc.trans_le lower) (sq_nonneg B)
  have ha := pos.trans_le sub
  refine ⟨ha, (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm]), ?_⟩
  rw [div_le_div_iff₀ hC ha]
  calc
    _ ≤ B^2*G*A := mul_le_mul_of_nonneg_right lower ha.le
    _ = G*(B^2*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left up pos.le
end Packing

/-- The exact square-root singularity at a turn is integrable.
Use Cauchy's mean value theorem so no endpoint derivative is needed. -/
theorem clock {S K C : ℝ} (hs : 0 < S) (lt : S < K)
    {f g u v : ℝ → ℝ} (cf : ContinuousOn f (Icc S K)) (cg : ContinuousOn g (Icc S K))
    (df : ∀ s ∈ Ioo S K, HasDerivAt f (u s)⁻¹ s)
    (dg : ∀ s ∈ Ioo S K, HasDerivAt g (v s)⁻¹ s)
    (speeds : ∀ s ∈ Ioo S K, let q := Real.sqrt (s⁻¹ - K⁻¹)
      q ≤ u s ∧ q ≤ v s ∧ s^2 * |u s ^ 2 - v s ^ 2| ≤ C * q^2) :
    |(f K - g K) - (f S - g S)| ≤ C * Real.sqrt (S⁻¹ - K⁻¹) := by
  let q := fun s : ℝ => Real.sqrt (s⁻¹ - K⁻¹)
  have ci : ContinuousOn (fun s : ℝ => s⁻¹) (Icc S K) :=
    continuousOn_id.inv₀ (fun _ h => (hs.trans_le h.1).ne')
  have cq : ContinuousOn q (Icc S K) :=
    (ci.sub (continuousOn_const (c := K⁻¹))).sqrt
  have qp (s) (h : s ∈ Ioo S K) : 0 < s⁻¹ - K⁻¹ :=
    sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt (hs.trans h.1) h.2)
  have dq (s) (h : s ∈ Ioo S K) :
      HasDerivAt q (-(s^2)⁻¹ / (2*q s)) s :=
    ((hasDerivAt_inv (hs.trans h.1).ne').sub_const K⁻¹).sqrt (qp s h).ne'
  obtain ⟨s,h,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => f x - g x)
    (fun x => (u x)⁻¹ - (v x)⁻¹) lt (cf.sub cg) (fun x hx => (df x hx).sub (dg x hx))
    q (fun x => -(x^2)⁻¹ / (2*q x)) cq dq
  have sp := hs.trans h.1
  have p : 0 < q s := Real.sqrt_pos.mpr (qp s h)
  have z : q K = 0 := by simp [q]
  have a : 0 ≤ q S := Real.sqrt_nonneg _
  obtain ⟨hu,hv,gap⟩ := speeds s h
  have pu := p.trans_le hu
  have pv := p.trans_le hv
  have b : 2 * q s ^ 3 ≤ u s * v s * (u s + v s) := by
    calc
      _ = q s * q s * (q s + q s) := by ring
      _ ≤ _ := by gcongr
  have eq : (f K - g K) - (f S - g S) =
      q S * (2*q s*s^2) * (v s - u s) / (u s*v s) := by
    rw [z] at e
    field_simp at e ⊢
    linarith
  rw [eq, abs_div, abs_mul, abs_of_pos (mul_pos pu pv),
    abs_of_nonneg (by positivity : 0 ≤ q S * (2*q s*s^2))]
  apply (div_le_iff₀ (mul_pos pu pv)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos (add_pos pu pv) (sq_pos_of_pos p))
  have fac : |v s - u s| * (u s + v s) = |u s ^ 2 - v s ^ 2| := by
    rw [abs_sub_comm, ← abs_of_pos (add_pos pu pv), ← abs_mul, mul_comm, ← sq_sub_sq]
  have cn : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((show 0 ≤ s^2 * |u s ^ 2 - v s ^ 2| by positivity).trans gap) (sq_pos_of_pos p)
  calc
    _ = q S * (2*q s^3) * (s^2 * |u s ^ 2 - v s ^ 2|) := by rw [← fac]; ring
    _ ≤ q S * (u s*v s*(u s+v s)) * (C * q s^2) := by gcongr
    _ = _ := by ring

end ThreeBody.Survivor
