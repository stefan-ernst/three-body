module

public import SpatialKAM.MidpointJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local scalar homological equation ⇒ spatial canonical normalization.
The action box, radii and two-sided analytic change are all outputs.
It suffices to check the determinant at a single separated action. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set MeasureTheory Midpoint
open scoped Topology

/-- Infinitesimal rotation in momentum-first coordinates. -/
def spinField (w : Slow) (z : Phase 3) : Base :=
  (0, fun i => -(w i * z.2 i), fun i => w i * z.1 i)

structure Generator where
  center : Fast
  positive : 0 < center 0
  gap : 4 * center 0 < center 1
  G : Base → ℝ
  β : Fast → Torsion
  quarticAt : ∀ᶠ I in 𝓝 center, QuarticAt G I
  invariant : ∀ᶠ I in 𝓝 center, ∀ z, fderiv ℝ G (I,z) (Midpoint.turn (I,z)) = 0
  solve : ∀ᶠ I in 𝓝 center, ∀ z,
    fderiv ℝ G (I,z) (spinField (frequencies I) z) = quartic I z - actionForm (β I) z
  symm : ∀ᶠ I in 𝓝 center, (β I).IsSymm
  regular : ∀ᶠ I in 𝓝 center, ContinuousAt (fun J => (β J).det) I
  torsion : (β center).det ≠ 0

namespace Generator

private theorem cross_term (I : Fast) (z : Phase 3) (L : Base →L[ℝ] ℝ) :
    pairing I z ((6 : ℝ) • (proj (sharp L)).2) / 6 =
      -L (spinField (frequencies I) z) := by
  let w := frequencies I
  let v := assemble (0 : Fast) (0 : Fast) (fun i => -(w i * z.2 i)) (fun i => w i * z.1 i)
  have hv : proj v = spinField (frequencies I) z := project_assemble _ _ _ _
  rw [← hv, ← form, KAM.symplecticForm, Fin.sum_univ_add]
  simp only [v, assemble, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
    sub_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib,
    pairing, quadratic, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (proj (sharp L)).2.1 i = (sharp L).2 (Fin.natAdd 2 i) := rfl
  have hq : (proj (sharp L)).2.2 i = (sharp L).1 (Fin.natAdd 2 i) := rfl
  simp only [oscillatorAction, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hp, hq, w]
  ring

theorem shrink {a : Fast} (hp : 0 < a 0) (hg : 4 * a 0 < a 1)
    {P : Base → Prop} (h : ∀ᶠ x in 𝓝 (a,(0 : Phase 3)), P x) :
    ∃ l u : Fast, ∃ r : ℝ, a ∈ box l u ∧ 0 < r ∧ Window l u (2*r) ∧ (2*(2*r))^2 < l 0 ∧
      ∀ I ∈ Icc l u, ∀ z : Phase 3, (∀ j, z.1 j ^ 2 + z.2 j ^ 2 ≤ r^2) → P (I,z) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min δ (min 1 (min (a 0 / 18)
    ((a 1 - 4 * a 0) / 6))) from lt_min hδ (lt_min one_pos (lt_min (by linarith) (by linarith))))
  simp only [lt_min_iff] at hr'
  let l := fun i => a i - r
  let u := fun i => a i + r
  have hw : Window l u (2*r) :=
    ⟨fun i => by dsimp [l,u]; linarith, by linarith, by dsimp [l]; nlinarith,
      by dsimp [l,u]; linarith⟩
  have ha : a ∈ box l u := fun i _ => by
    change a i - r < a i ∧ a i < a i + r
    constructor <;> linarith
  refine ⟨l,u,r,ha,hr,hw,by dsimp [l]; nlinarith, fun I hI z hz => hs ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
    Prod.norm_def]
  refine lt_of_le_of_lt (max_le ?_ (max_le ?_ ?_)) hr'.1
  · refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h₁ : a i - r ≤ I i := hI.1 i
    have h₂ : I i ≤ a i + r := hI.2 i
    constructor <;> linarith
  all_goals
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hz j, sq_nonneg (z.1 j), sq_nonneg (z.2 j)]

variable (A : Generator)

private structure Good (m n : Base → Base) (x : Base) : Prop where
  analytic : AnalyticAt ℝ m x
  generator : AnalyticAt ℝ A.G (m x)
  left : m (side A.G (-1/2) x) = x
  right : ∀ᶠ y in 𝓝 x, side A.G (-1/2) (m y) = y
  undo : n (side A.G (1/2) (m x)) = m x
  conserved : fderiv ℝ A.G (m x) (Midpoint.turn (m x)) = 0
  homogeneous : ∀ᶠ J in 𝓝 x.1, QuarticAt A.G J
  identity : ∀ z, fderiv ℝ A.G (x.1,z) (spinField (frequencies x.1) z) =
    quartic x.1 z - actionForm (A.β x.1) z
  symmetric : (A.β x.1).IsSymm
  continuous : ContinuousAt (fun I => (A.β I).det) x.1
  nonzero : (A.β x.1).det ≠ 0

private theorem local_data : ∃ m n, ∀ᶠ x in 𝓝 (A.center,(0 : Phase 3)), A.Good m n x := by
  obtain ⟨m,hm,h0,hl,hr⟩ := inverse A.quarticAt (-1/2)
  obtain ⟨n,_,_,hn,_⟩ := inverse A.quarticAt (1/2)
  have ht : Filter.Tendsto m (𝓝 (A.center,0)) (𝓝 (A.center,0)) := by
    simpa only [h0] using hm.continuousAt.tendsto
  have hf : Filter.Tendsto (@Prod.fst Fast (Phase 3)) (𝓝 (A.center,0)) (𝓝 A.center) :=
    continuousAt_fst.tendsto
  have hd := A.regular.self_of_nhds.eventually_ne A.torsion
  refine ⟨m,n,?_⟩
  filter_upwards [hm.eventually_analyticAt, hl, hr.eventually_nhds, ht.eventually hn,
    ht.eventually (hf.eventually A.invariant), ht.eventually (hf.eventually A.quarticAt),
    hf.eventually A.quarticAt.eventually_nhds, hf.eventually A.solve, hf.eventually A.symm,
    hf.eventually A.regular, hf.eventually hd] with x ha hb hc he hi hg hq hs hy hk hz
  exact ⟨ha, hg.analytic _, hb, hc, he, hi _, hq, hs, hy, hk, hz⟩

private theorem into {l u : Fast} {r : ℝ} (ψ : Active → Active)
    (hf : ∀ z, (proj (ψ z)).1 = (proj z).1)
    (hm : ∀ z ∈ tube (box l u) r, deficit (ψ z) 0 = deficit z 0) :
    MapsTo ψ (tube (box l u) r) (tube (box l u) (2*r)) := by
  intro z hz
  refine ⟨show (proj (ψ z)).1 ∈ box l u by rw [hf]; exact hz.1, fun j => ?_⟩
  have he := hm z hz
  simp only [deficit, Fin.sum_univ_three, oscillatorAction] at he
  have hn (i : Fin 3) : 0 ≤ slow (a := 2) (ψ z).2 i ^ 2 + slow (a := 2) (ψ z).1 i ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hz.2 0, hz.2 1, hz.2 2, hn 0, hn 1, hn 2, sq_nonneg r]

include A in
theorem realization : Nonempty QuarticStep := by
  obtain ⟨m,n,h⟩ := A.local_data
  obtain ⟨l,u,r,_,hr,hw,hroom,hs⟩ := shrink A.positive A.gap h
  have ht {z : Active} (hz : z ∈ closure (tube (box l u) r)) : A.Good m n (proj z) := by
    obtain ⟨hi,hj⟩ := Window.bounds hz
    exact hs _ ⟨fun i => (hi i).1, fun i => (hi i).2⟩ _ hj
  have hb {I : Fast} (hI : I ∈ Icc l u) : A.Good m n (I,0) :=
    hs I hI 0 (by simp [sq_nonneg])
  have hc {I : Fast} (hI : I ∈ box l u) : A.Good m n (I,0) :=
    hb ⟨fun i => (hI i trivial).1.le, fun i => (hI i trivial).2.le⟩
  have ha : AnalyticOnNhd ℝ (lift A.G m) (closure (tube (box l u) r)) :=
    fun _ hz => analytic_lift A.G (ht hz).analytic (ht hz).generator
  have hm : ∀ z ∈ tube (box l u) r, deficit (lift A.G m z) 0 = deficit z 0 := by
    intro z hz
    have hd := ht (subset_closure hz)
    exact moment A.G hd.right.self_of_nhds hd.conserved
  let N : Change := {
    l := l, u := u, r := r, R := 2*r, window := hw, pos := hr, le := by linarith
    ψ := lift A.G m
    analytic := ha
    into := (into _ (actions A.G m) hm).closure_of_continuousOn fun x hx =>
      (ha x hx).continuousAt.continuousWithinAt
    injective := by
      intro x hx y hy he
      have h₁ := ht (subset_closure hx)
      have h₂ := ht (subset_closure hy)
      have he' := congrArg proj he
      rw [output A.G h₁.right.self_of_nhds, output A.G h₂.right.self_of_nhds] at he'
      have he'' := congrArg n he'
      rw [h₁.undo, h₂.undo] at he''
      unfold lift at he
      rw [he''] at he
      exact add_right_cancel he
    canonical := by
      intro z hz
      have hd := ht (subset_closure hz)
      exact canonical A.G hd.analytic hd.generator hd.right
    actions := fun z _ => actions A.G m z
    moment := hm }
  have jets (I : Fast) (hi : I ∈ box l u) (z : Phase 3) :
      deriv (N.ray I z) 0 = z ∧ iteratedDeriv 3 (N.ray I z) 0 = (6 : ℝ) • cubic A.G (I,z) := by
    have hd := hc hi
    have h0 := hd.left
    rw [hd.homogeneous.self_of_nhds.stationary] at h0
    exact Midpoint.jet hd.homogeneous hd.analytic h0 hd.right z
  refine ⟨{ toChange := N, room := hroom, tangent := fun I hi z => (jets I hi z).1
            β := A.β, symm := fun _ hi => (hc hi).symmetric
            regular := fun _ hi => (hb hi).continuous.continuousWithinAt
            torsion := fun _ hi => (hb hi).nonzero
            cancel := ?_ }⟩
  intro I hi z
  rw [(jets I hi z).2, cubic, Midpoint.field, cross_term, (hc hi).identity z]
  ring

include A in
theorem five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S := by
  obtain ⟨N⟩ := A.realization
  exact N.five_tori hc

end Generator
end SpatialKAM.RPS
