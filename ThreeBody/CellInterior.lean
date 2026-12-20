module
public import ThreeBody.PredictionGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-159. Count witnesses away from the boundary of their own
prescribed cell. Only boxes, not the witness class, need be measurable. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellDegree
open PlanetaryBlocks MeasureTheory Set

private theorem size (a : Space) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (cube a h) = h^12 := by
  have le : a ≤ fun i => a i+h := fun _ => le_add_of_nonneg_right hh
  unfold Measure.real cube
  rw [Real.volume_pi_Ico_toReal le]
  simp

private theorem finite (a : Space) (h : ℝ) : volume (cube a h) ≠ ⊤ := by
  simp [cube,Real.volume_pi_Ico]

def core (a : Space) (h τ : ℝ) :=
  cube (fun k => a k+τ*h) ((1-2*τ)*h)

theorem margins {x a : Space} {h τ : ℝ} (hx : x ∈ core a h τ) (i : Fin 12) :
    a i+τ*h ≤ x i ∧ x i < a i+h-τ*h := by
  obtain ⟨lo,hi⟩ := hx i trivial
  exact ⟨lo,by linarith⟩

private theorem strips (a : Space) {h τ : ℝ} (hh : 0 < h) (ht : 0 < τ) (small : τ ≤ 1/4) :
    volume.real (cube a h \ core a h τ) ≤ 24*τ*h^12 := by
  have sub : core a h τ ⊆ cube a h := by
    intro x hx i _
    obtain ⟨lo,hi⟩ := margins hx i
    constructor <;> nlinarith
  have measurable : MeasurableSet (core a h τ) :=
    MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)
  rw [measureReal_sdiff sub measurable (finite a h),size a hh.le,core,
    size _ (mul_nonneg (by linarith) hh.le),mul_pow]
  have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2*τ) by linarith) 12
  norm_num at bern
  nlinarith [mul_le_mul_of_nonneg_right bern (pow_nonneg hh.le 12)]

theorem interior {S : Set Space} {a : Anchor} (sub : S ⊆ box a) (pos : 0 < volume S) :
    ∃ η τ : ℝ, 0 < η ∧ 0 < τ ∧ τ ≤ 1/4 ∧ ∀ B : ℕ,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, ∃ x ∈ S, x ∈ core (embed (point a B i)) (1/2^B) τ := by
  classical
  have hv : 0 < volume.real S :=
    ENNReal.toReal_pos pos.ne' (measure_ne_top_of_subset sub (finite (origin a) 1))
  let τ := min (volume.real S/48) (1/4)
  have ht : 0 < τ := lt_min (by positivity) (by norm_num)
  have small : τ ≤ 1/4 := min_le_right ..
  refine ⟨volume.real S/2,τ,by positivity,ht,small,fun B => ?_⟩
  let h : ℝ := 1/2^B
  have hh : 0 < h := by unfold h; positivity
  let y := fun i : Address B => embed (point a B i)
  let cell := fun i => cube (y i) h
  let strip := fun i => cell i \ core (y i) h τ
  let G := Finset.univ.filter fun i => ∃ x ∈ S, x ∈ core (y i) h τ
  have cover : S ⊆ (⋃ i ∈ G, cell i) ∪ (⋃ i ∈ (Finset.univ : Finset (Address B)), strip i) := by
    intro x hx
    have eq : ((2^B : ℕ):ℝ)*h = 1 := by unfold h; push_cast; field_simp
    obtain ⟨i,hi⟩ := locate (N := 2^B) hh
      (show x ∈ cube (origin a) (((2^B : ℕ):ℝ)*h) by rw [eq]; exact sub hx)
    have inside : x ∈ cell i := by unfold cell y; rw [embed_point]; exact hi
    by_cases good : x ∈ core (y i) h τ
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,hx,good⟩,inside⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,inside,good⟩)
  have all : volume.real S ≤ G.card*h^12 + 24*τ := by
    have fin := measure_union_ne_top
      (measure_biUnion_ne_top G.finite_toSet (f := cell) (fun i _ => finite (y i) h))
      (measure_biUnion_ne_top Finset.univ.finite_toSet (f := strip) (μ := volume)
        (fun i _ => measure_ne_top_of_subset sdiff_subset (finite (y i) h)))
    apply (measureReal_mono cover fin).trans
    apply (measureReal_union_le ..).trans
    apply add_le_add
    · apply (measureReal_biUnion_finset_le G cell).trans
      simp [cell,size _ hh.le]
    · apply (measureReal_biUnion_finset_le Finset.univ strip).trans
      apply (Finset.sum_le_sum fun i _ => strips (y i) hh ht small).trans
      simp [Address,h]
      field_simp
      exact le_of_eq (by ring)
  refine ⟨G,?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have frac : volume.real S/2 ≤ G.card*h^12 := by
    linarith [show τ ≤ volume.real S/48 from min_le_left ..]
  apply (mul_le_mul_of_nonneg_right frac (by positivity : 0 ≤ ((2:ℝ)^B)^12)).trans_eq
  rw [mul_assoc,← mul_pow]
  simp [h]

end ThreeBody.PredictionTarget.CellDegree
