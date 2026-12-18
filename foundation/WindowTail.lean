module
public import Bridge
public import ThreeBody.SpaceFlyoutEquivalence
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! TB-77. A last visit to a closed diameter ball, with an ordinary
prefix and a restarted, collision-free tidal tail in physical time. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Window
open Set Filter Topology Space Space.Burrau Space.Tidal Space.Tidal.Detection

def size (P : Triple3) : ℝ :=
  max ‖P.1-P.2.1‖ (max ‖P.1-P.2.2‖ ‖pair P‖)

theorem outer_le (M : Masses) (P : Triple3) : outerRadius M P ≤ size P := by
  have e : Flyout.offset M P =
      Flyout.left M • (P.1-P.2.1) + Flyout.right M • (P.1-P.2.2) := by
    rw [Flyout.offset_eq,show Flyout.left M = 1-Flyout.right M by
      linarith only [Flyout.split M]]
    module
  rw [outerRadius,e]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Flyout.left_pos M).le,
    Real.norm_of_nonneg (Flyout.right_pos M).le]
  calc
    _ ≤ Flyout.left M * size P + Flyout.right M * size P :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (Flyout.left_pos M).le)
        (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_right ..))
          (Flyout.right_pos M).le)
    _ = _ := by rw [← add_mul,Flyout.split,one_mul]

variable {R L U t : ℝ} {M : Masses} {X V : ℝ → Triple3}

def visits (X : ℝ → Triple3) (R : ℝ) := {t | 0 ≤ t ∧ size (X t) ≤ R}

theorem last_mono {S a b : ℝ} (h : R ≤ S)
    (ha : IsGreatest (visits X R) a) (hb : IsGreatest (visits X S) b) : a ≤ b :=
  hb.2 ⟨ha.1.1,ha.1.2.trans h⟩

theorem last (hl : 0 < L) (lu : L ≤ U) (inside : size (X L) ≤ R)
    (cont : ContinuousOn X (Icc 0 U)) (away : ∀ t ≥ U, R < size (X t)) :
    ∃ τ ∈ Ico L U, IsGreatest (visits X R) τ := by
  have cs : ContinuousOn (fun s => size (X s)) (Icc 0 U) :=
    (cont.fst.sub cont.snd.fst).norm.sup
      ((cont.fst.sub cont.snd.snd).norm.sup (cont.snd.snd.sub cont.snd.fst).norm)
  let K := {s ∈ Icc 0 U | size (X s) ≤ R}
  have ck : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le cs continuousOn_const) (fun _ h => h.1)
  have mem : L ∈ K := ⟨⟨hl.le,lu⟩,inside⟩
  obtain ⟨τ,hτ,mx⟩ := ck.exists_isMaxOn ⟨_,mem⟩ continuousOn_id
  have lt (s : ℝ) (hs : size (X s) ≤ R) : s < U :=
    lt_of_not_ge fun h => (away s h).not_ge hs
  exact ⟨τ,⟨mx mem,lt _ hτ.2⟩,⟨hτ.1.1,hτ.2⟩,fun s hs =>
    mx (show s ∈ K from ⟨⟨hs.1,(lt s hs.2).le⟩,hs.2⟩)⟩

def joinAt (U : ℝ) (X f : ℝ → Triple3) (t : ℝ) :=
  if t ≤ U then X t else f (t-U)

private theorem right_eq {f : ℝ → Triple3} (e : f 0 = X U) (h : U ≤ t) :
    joinAt U X f t = f (t-U) := by
  rcases h.eq_or_lt with rfl|lt
  · simp [joinAt,e]
  simp [joinAt,lt.not_ge]

private theorem derivative {f : ℝ → Triple3} {z : Triple3} (e : f 0 = X U)
    (a : t ≤ U → HasDerivAt X z t) (b : U ≤ t → HasDerivAt f z (t-U)) :
    HasDerivAt (joinAt U X f) z t := by
  have d (h : U ≤ t) : HasDerivAt (fun s => f (s-U)) z t := by
    simpa [Function.comp_def] using (b h).scomp t ((hasDerivAt_id' t).sub_const U)
  rcases lt_trichotomy t U with lt|rfl|gt
  · exact (a lt.le).congr_of_eventuallyEq
      ((gt_mem_nhds lt).mono fun s hs => ite_eq_left (le_of_lt hs))
  · have l : HasDerivWithinAt (joinAt t X f) z (Iic t) t :=
      (a le_rfl).hasDerivWithinAt.congr_of_mem (fun _ hs => ite_eq_left hs) le_rfl
    have r : HasDerivWithinAt (joinAt t X f) z (Ici t) t :=
      (d le_rfl).hasDerivWithinAt.congr_of_mem (fun _ hs => right_eq e hs) le_rfl
    simpa using l.union r
  exact (d gt.le).congr_of_eventuallyEq
    ((lt_mem_nhds gt).mono fun _ hs => right_eq e (le_of_lt hs))

def Ordinary (M : Masses) (X V : ℝ → Triple3) (t : ℝ) :=
  Sundman.ordinary (X t) ∧ HasDerivAt X (V t) t ∧ HasDerivAt V (M.accel (X t)) t

structure Escape (M : Masses) (X V : ℝ → Triple3) (R U : ℝ) : Prop where
  outside : R < outerRadius M (X U)
  speed : 0 < Flyout.speed M (X U) (V U)
  growth : ∀ t ≥ U, outerRadius M (X U) + Flyout.speed M (X U) (V U)/2*(t-U) ≤ size (X t)
  binary : ∃ a b : ℝ, 0 < a ∧ ∀ t ≥ U, ‖pair (X t)‖ ∈ Ioo a b
  first : Tendsto (fun t => ‖(X t).2.1-(X t).1‖) atTop atTop
  second : Tendsto (fun t => ‖(X t).2.2-(X t).1‖) atTop atTop

theorem Escape.away (h : Escape M X V R U) (ht : U ≤ t) : R < size (X t) :=
  h.outside.trans_le ((le_add_of_nonneg_right
    (mul_nonneg (half_pos h.speed).le (sub_nonneg.mpr ht))).trans (h.growth t ht))

theorem restart (arc : ∀ t ∈ Icc 0 U, Ordinary M X V t)
    (test : Detection.Test M (X U) (V U)) (out : R < outerRadius M (X U)) :
    ∃ Y W, (∀ t ≤ U, Y t = X t ∧ W t = V t) ∧
      (∀ t ≥ 0, Ordinary M Y W t) ∧ Escape M Y W R U := by
  have guard := test_iff_guard.mp test
  obtain ⟨D,f,H,tail⟩ := guard.passes.exists
  let Y := joinAt U X f
  let W := joinAt U V (deriv f)
  have old (s : ℝ) (hs : s ≤ U) : Y s = X s ∧ W s = V s := ⟨ite_eq_left hs,ite_eq_left hs⟩
  have new (s : ℝ) (hs : U ≤ s) : Y s = f (s-U) ∧ W s = deriv f (s-U) :=
    ⟨right_eq H.position hs,right_eq H.velocity.deriv hs⟩
  refine ⟨Y,W,old,?_,?_⟩
  · intro s hs
    have step (h : U ≤ s) := tail.motion _ (sub_nonneg.mpr h)
    refine ⟨?_,derivative H.position ?_ ?_,derivative H.velocity.deriv ?_ ?_⟩
    · rcases le_total s U with h|h
      · rw [(old s h).1]; exact (arc s ⟨hs,h⟩).1
      rw [(new s h).1]
      exact (tail.apart _ (sub_nonneg.mpr h)).ordinary
        (lt_min (by rw [H.position]; exact guard.passes.clear) guard.settings.lower)
    · intro h; rw [(old s h).2]; exact (arc s ⟨hs,h⟩).2.1
    · intro h; rw [(new s h).2]; exact (step h).1
    · intro h; rw [(old s h).1]; exact (arc s ⟨hs,h⟩).2.2
    · intro h; rw [(new s h).1]; exact (step h).2
  have shift : Tendsto (fun s => s-U) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a+U)] with s h
    exact le_sub_iff_add_le.mpr h
  have eq : Y =ᶠ[atTop] (fun s => f (s-U)) :=
    (eventually_ge_atTop U).mono fun s hs => (new s hs).1
  refine ⟨?_,?_,?_,⟨_,guard.settings.L,guard.settings.lower,?_⟩,?_,?_⟩
  · rwa [(old U le_rfl).1]
  · rw [(old U le_rfl).1,(old U le_rfl).2]; exact guard.outward
  · intro s hs
    rw [(old U le_rfl).1,(old U le_rfl).2,(new s hs).1]
    have g := tail.distance _ (sub_nonneg.mpr hs)
    rw [H.position,sub_zero] at g
    exact g.trans (outer_le M _)
  · intro s hs; rw [(new s hs).1]; exact tail.pair_bounds _ (sub_nonneg.mpr hs)
  · apply (tail.left_limit.comp shift).congr'
    filter_upwards [eq] with s he
    simp only [Function.comp_apply,he]
  · apply (tail.right_limit.comp shift).congr'
    filter_upwards [eq] with s he
    simp only [Function.comp_apply,he]

end ThreeBody.Window
