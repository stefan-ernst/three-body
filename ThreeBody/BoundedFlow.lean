module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global existence for a bounded locally Lipschitz auxiliary field.
Use Picard–Lindelöf on arbitrarily large boxes, then glue by uniqueness. -/
@[expose] public section
namespace ThreeBody
open Metric Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : ℝ → E → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem box_lipschitz (hf : LocallyLipschitz (Function.uncurry F))
    {s : Set E} (hs : IsCompact s) (r : ℝ) :
    ∃ K, ∀ t ∈ Icc (-r) r, LipschitzOnWith K (F t) s := by
  obtain ⟨K, hk⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc (a := -r) (b := r)).prod hs)
  refine ⟨K * 1, fun t ht => ?_⟩
  exact hk.comp (LipschitzWith.prodMk_left t).lipschitzOnWith fun _ hx => ⟨ht, hx⟩

theorem bounded_flow (hf : LocallyLipschitz (Function.uncurry F))
    (L : ℝ≥0) (hb : ∀ t x, ‖F t x‖ ≤ L) (x₀ : E) :
    ∃ f : ℝ → E, f 0 = x₀ ∧ ∀ t, HasDerivAt f (F t (f t)) t := by
  let R (a : ℝ) := |a| + 1
  have pos (a : ℝ) : 0 < R a := by unfold R; positivity
  have localFlow (a : ℝ) : ∃ f : ℝ → E, f 0 = x₀ ∧
      ∀ t, |t| < R a → HasDerivAt f (F t (f t)) t := by
    let r : ℝ≥0 := ⟨L * R a, mul_nonneg L.coe_nonneg (pos a).le⟩
    obtain ⟨K, hk⟩ := box_lipschitz hf (isCompact_closedBall x₀ r) (R a)
    let t₀ : Icc (-(R a)) (R a) := ⟨0, neg_nonpos.mpr (pos a).le, (pos a).le⟩
    have pl : IsPicardLindelof F t₀ x₀ r 0 L K := by
      refine ⟨hk, fun x _ => ?_, fun t _ x _ => hb t x, ?_⟩
      · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      · simp [t₀, r]
        exact le_rfl
    obtain ⟨f, h0, hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨f, h0, fun t ht => ?_⟩
    obtain ⟨l, u⟩ := abs_lt.mp ht
    exact (hd t ⟨l.le, u.le⟩).hasDerivAt (Icc_mem_nhds l u)
  choose f h0 hd using localFlow
  have agree (a b t : ℝ) (ha : |t| < R a) (hb' : |t| < R b) : f a t = f b t := by
    let r := (|t| + min (R a) (R b)) / 2
    have ht : |t| < r := by unfold r; linarith [lt_min ha hb']
    have hr : r < min (R a) (R b) := by unfold r; linarith [lt_min ha hb']
    have hp := lt_of_le_of_lt (abs_nonneg t) ht
    have der (i : ℝ) (hi : r < R i) (s : ℝ) (hs : s ∈ Icc (-r) r) :=
      hd i s (lt_of_le_of_lt (abs_le.mpr hs) hi)
    have da := der a (lt_min_iff.mp hr).1
    have db := der b (lt_min_iff.mp hr).2
    have ca : ContinuousOn (f a) (Icc (-r) r) := fun s hs =>
      (da s hs).continuousAt.continuousWithinAt
    have cb : ContinuousOn (f b) (Icc (-r) r) := fun s hs =>
      (db s hs).continuousAt.continuousWithinAt
    obtain ⟨K, hk⟩ := box_lipschitz hf ((isCompact_Icc.image_of_continuousOn ca).union
      (isCompact_Icc.image_of_continuousOn cb)) r
    have eq := ODE_solution_unique_of_mem_Icc (v := F)
      (s := fun _ => f a '' Icc (-r) r ∪ f b '' Icc (-r) r)
      (fun s hs => hk s (Ioo_subset_Icc_self hs))
      (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hp, hp⟩)
      ca (fun s hs => da s (Ioo_subset_Icc_self hs))
      (fun s hs => Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
      cb (fun s hs => db s (Ioo_subset_Icc_self hs))
      (fun s hs => Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩) ((h0 a).trans (h0 b).symm)
    exact eq (abs_le.mp ht.le)
  have inside (t : ℝ) : |t| < R t := lt_add_of_pos_right _ one_pos
  refine ⟨fun t => f t t, h0 0, fun t => (hd t t (inside t)).congr_of_eventuallyEq ?_⟩
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (inside t))] with s hs
  exact agree s t s (inside s) hs

end ThreeBody
