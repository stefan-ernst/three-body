module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith

/-! TB-84 / R18-P. Nullity on a crossing section and the obstruction
to exchanging binaries on a whole parabolic phase circle. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ParabolicSection
open Set MeasureTheory Filter

abbrev Chart (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

/-- The parameter count is *after* projection to the incoming graph.
No transversality of the two exceptional sets is assumed. -/
theorem thin {s : Set (Chart n)} {domain : ℕ → Set (Chart m)}
    {param : ℕ → Chart m → Chart n} (lt : m < n)
    (diff : ∀ i, DifferentiableOn ℝ (param i) (domain i))
    (cover : s ⊆ ⋃ i, param i '' domain i) : volume s = 0 := by
  apply measure_mono_null cover
  apply measure_iUnion_null
  intro i
  have h : Module.finrank ℝ (Chart m) < (n : ℝ) := by simpa [Chart] using lt
  have z := (diff i).hausdorffMeasure_image_eq_zero (Nat.cast_nonneg n)
    (by rw [Real.hausdorffMeasure_of_finrank_lt h]; rfl)
  have eq : (μH[n] : Measure (Chart n)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin n))
  rwa [eq] at z

/-- Use lines through one nonzero value, then swap direction and
line parameter. The analytic function need only exist on the chart. -/
theorem sheet {U : Set (Chart n)} (op : IsOpen U) (cv : Convex ℝ U)
    {f : Chart n → ℝ} (an : AnalyticOnNhd ℝ f U)
    (pos : 0 < volume {x ∈ U | f x = 0}) : EqOn f 0 U := by
  intro a ha
  change f a = 0
  by_contra ne
  let Z := {x ∈ U | f x = 0}
  have mz : MeasurableSet Z := by
    have e : Z = U \ (U ∩ f ⁻¹' ({0} : Set ℝ)ᶜ) := by ext; simp [Z]
    rw [e]
    exact op.measurableSet.diff (an.continuousOn.isOpen_inter_preimage op
      isClosed_singleton.isOpen_compl).measurableSet
  let r (x : Chart n) (t : ℝ) := t • (x - a) + a
  have along (x : Chart n) : ∀ᵐ t ∂volume, r x t ∉ Z := by
    have pre : Convex ℝ (r x ⁻¹' U) := by
      convert cv.affine_preimage (AffineMap.lineMap (k := ℝ) a x) using 1
      ext t
      simp [r, AffineMap.lineMap_apply_module']
    have ar : AnalyticOnNhd ℝ (f ∘ r x) (r x ⁻¹' U) := by
      intro t ht
      exact (an (r x t) ht).comp (f := r x) (by unfold r; fun_prop)
    have me : MeasurableSet (r x ⁻¹' U) := op.measurableSet.preimage (by unfold r; fun_prop)
    rcases ar.eqOn_zero_or_eventually_ne_zero_of_preconnected pre.isPreconnected with h|h
    · exact False.elim (ne (by simpa [r] using h (show 0 ∈ r x ⁻¹' U by simpa [r] using ha)))
    have e : ∀ᵐ t ∂volume.restrict (r x ⁻¹' U), (f ∘ r x) t ≠ 0 :=
      ae_restrict_le_codiscreteWithin me h
    filter_upwards [ae_restrict_iff' me |>.mp e] with t ht
    exact fun hz => ht hz.1 hz.2
  have swap : ∀ᵐ t ∂volume, ∀ᵐ x ∂volume, r x t ∉ Z :=
    (Measure.ae_ae_comm (p := fun x t => r x t ∉ Z)
      (mz.compl.preimage (show Measurable (fun p : Chart n × ℝ => r p.1 p.2) by
        unfold r; fun_prop))).mp (Eventually.of_forall along)
  have nz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,h⟩ := (nz.and swap).exists
  let s := {x | r x t ∈ Z}
  have ms : volume s = 0 := by simpa [ae_iff, s] using h
  have sub : Z ⊆ (fun x => r x t) '' s := by
    intro y hy
    refine ⟨r y t⁻¹, ?_, ?_⟩
    · simpa [s, r, smul_smul, ht] using hy
    · simp [r, smul_smul, ht]
  have dr : DifferentiableOn ℝ (fun x => r x t) s := by unfold r; fun_prop
  have zero := dr.hausdorffMeasure_image_eq_zero
    (Nat.cast_nonneg (Fintype.card (Fin n))) (by rwa [hausdorffMeasure_pi_real])
  rw [hausdorffMeasure_pi_real] at zero
  exact pos.ne' (measure_mono_null sub zero)

/-- If the missed mass exceeds the trapping contribution, some nonempty
open family of phase circles has no witnessing phase. `base` forgets
the incoming phase, `witness` records bases admitting a strict escape,
and `saturate` is the dynamical continuation input. The functions `f`
test individual finite passages to outgoing parabolic graphs. -/
theorem obstruction {B : Type*} [TopologicalSpace B]
    {base : Chart n → B} {witness : Set B}
    {miss trapped exceptional : Set (Chart n)}
    {U : ℕ → Set (Chart n)} {f : ℕ → Chart n → ℝ}
    (op : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i))
    (proj : ∀ i, IsOpen (base '' U i))
    (an : ∀ i, AnalyticOnNhd ℝ (f i) (U i))
    (saturate : ∀ i, EqOn (f i) 0 (U i) → Disjoint (base '' U i) witness)
    (negligible : volume exceptional = 0)
    (cover : miss ⊆ trapped ∪ exceptional ∪ ⋃ i, {x ∈ U i | f i x = 0})
    (gap : volume trapped < volume miss) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ Disjoint V witness := by
  by_contra h
  have null : volume (⋃ i, {x ∈ U i | f i x = 0}) = 0 := by
    apply measure_iUnion_null
    intro i
    by_contra! nz
    have pos := pos_of_ne_zero nz
    have full := sheet (op i) (cv i) (an i) pos
    have nonempty : (U i).Nonempty :=
      (nonempty_of_measure_ne_zero nz).mono (sep_subset _ _)
    exact h ⟨_, proj i, nonempty.image base, saturate i full⟩
  apply gap.not_ge
  refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
  rw [null, add_zero]
  exact (measure_union_le _ _).trans (by rw [negligible, add_zero])

/-- Lifting the outgoing epoch on an arc shorter than one incoming
period cannot gain or lose a whole outgoing period. -/
theorem arc {a b Q : ℝ} {f : ℝ → ℝ} (ab : a ≤ b) (q : 0 < Q)
    (ct : ContinuousOn f (Icc a b))
    (inj : ∀ t ∈ Icc a b, f t ≠ f a + Q ∧ f t ≠ f a - Q) :
    |f b - f a| < Q := by
  apply abs_lt.mpr
  constructor
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' ab ct
      (show f a - Q ∈ Icc (f b) (f a) from ⟨by linarith, by linarith⟩)
    exact (inj t ht).2 e
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc ab ct
      (show f a + Q ∈ Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
    exact (inj t ht).1 e

/-- The physical epoch shifts by the input period. Once the whole
circle continues, injectivity excludes a shorter output period. -/
theorem period_le {P Q : ℝ} {f : ℝ → ℝ} (p : 0 < P) (q : 0 < Q)
    (ct : ContinuousOn f (Icc 0 P)) (shift : f P = f 0 + P)
    (inj : ∀ t ∈ Ioo 0 P, f t ≠ f 0 + Q) : P ≤ Q := by
  by_contra! h
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc p.le ct
    (show f 0 + Q ∈ Icc (f 0) (f P) from ⟨by linarith, by linarith⟩)
  exact inj t ⟨ht.1.lt_of_ne (by rintro rfl; linarith),
    ht.2.lt_of_ne (by rintro rfl; linarith)⟩ e

/-- Continue an open passage interval `S` from phase zero. The physical
input `extend` says that a bounded flight time rules out losing the
passage at a finite endpoint. `clock` is the primitive identity, and
`close` gives repeatability of the flight and minimal output period. -/
theorem circle {P Q : ℝ} {S : Set ℝ} {f D : ℝ → ℝ}
    (p : 0 < P) (q : 0 < Q) (op : IsOpen S) (interval : OrdConnected S)
    (start : 0 ∈ S) (ct : ContinuousOn f S)
    (clock : ∀ t ∈ S, f t - f 0 = t + D t - D 0)
    (inj : ∀ t ∈ S, t ∈ Ico 0 P → f t ≠ f 0 + Q ∧ f t ≠ f 0 - Q)
    (extend : ∀ M : ℝ, (∀ t ∈ S ∩ Ico 0 P, D t ≤ M) → closure S ∩ Icc 0 P ⊆ S)
    (close : P ∈ S → D P = D 0 ∧ Q ≤ |f P - f 0|) :
    Icc 0 P ⊆ S ∧ P = Q := by
  have bound : ∀ t ∈ S ∩ Ico 0 P, D t ≤ D 0 + Q := by
    rintro t ⟨ht,lo,hi⟩
    have sub := interval.out start ht
    have h := arc lo q (ct.mono sub) fun s hs =>
      inj s (sub hs) ⟨hs.1, hs.2.trans_lt hi⟩
    linarith [(abs_lt.mp h).2, clock t ht]
  have all := isPreconnected_Icc.subset_of_closure_inter_subset op
    ⟨0, left_mem_Icc.mpr p.le, start⟩ (extend _ bound)
  have last := all (right_mem_Icc.mpr p.le)
  obtain ⟨same,minimal⟩ := close last
  have shift : f P - f 0 = P := by linarith [clock P last]
  rw [shift, abs_of_pos p] at minimal
  exact ⟨all, le_antisymm (period_le p q (ct.mono all) (by linarith)
    fun t ht => (inj t (all (Ioo_subset_Icc_self ht)) ⟨ht.1.le, ht.2⟩).1) minimal⟩

end ThreeBody.ParabolicSection
