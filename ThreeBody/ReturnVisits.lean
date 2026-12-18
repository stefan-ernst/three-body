module

public import ThreeBody.ReturnReverse
import Mathlib.Tactic.Linarith

/-! TB-98. Test translations between consecutive actual visits to one
open window. The return times tested are bounded independently of the
prediction horizon. No return identity is assumed at unvisited points. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k N : ℕ}
  {x y : M} {g : Slide → Z} {a : M → Slide} {U : Set M}

def atOffset (g : Slide → Z) (a : M → Slide) (y : M) (u : Slide) := g (a y + u)

structure Window (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (U : Set M) (N : ℕ)
    (g : Slide → Z) (a : M → Slide) : Prop where
  opened : IsOpen U
  start : x ∈ U
  zero : a x = 0
  reach : ∀ y, ∃ i ≤ N, S^[i] y ∈ U
  offset : ∀ y ∈ U, ContinuousAt a y
  value : ∀ y ∈ U, g (a y) = y.val
  hol : ∀ y ∈ U, AnalyticAt ℝ g (a y)
  graph : ∀ y ∈ U, ∀ᶠ u in 𝓝 (a y), liftState (g u) = g u
  next : ∀ n j : ℕ, 0 < j → j ≤ N+1 → S^[n] x ∈ U → S^[j] (S^[n] x) ∈ U →
    (∀ i : ℕ, 0 < i → i < j → S^[i] (S^[n] x) ∉ U) →
    (realStep p h)^[j] ∘ atOffset g a (S^[n] x) =ᶠ[𝓝 0] atOffset g a (S^[j] (S^[n] x))

private theorem limitTranslate {F G : Slide → Z} {b : M → Slide}
    (ca : ContinuousAt a y) (cb : ContinuousAt b y)
    (hf : AnalyticAt ℝ F (a y)) (hg : AnalyticAt ℝ G (b y))
    (near : ∃ᶠ z in 𝓝 y, atOffset F a z =ᶠ[𝓝 0] atOffset G b z) :
    atOffset F a y =ᶠ[𝓝 0] atOffset G b y := by
  obtain ⟨r,hr,fr⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨s,hs,gs⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let d := min (r/2) (s/2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos hs)
  have uniform {f : Slide → Z} {c : M → Slide} {t : ℝ}
      (ht : d ≤ t/2) (sub : ∀ w ∈ ball (c y) t, AnalyticAt ℝ f w)
      {z : M} (hz : c z ∈ ball (c y) d) :
      AnalyticOnNhd ℝ (atOffset f c z) (ball 0 d) := by
    intro u hu
    have mem : c z + u ∈ ball (c y) t := by
      apply mem_ball.mpr
      apply (dist_triangle _ (c z) _).trans_lt
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith [mem_ball_zero_iff.mp hu,mem_ball.mp hz]
    exact (sub _ mem).comp (f := fun w => c z + w) (analyticAt_const.add analyticAt_id)
  filter_upwards [ball_mem_nhds (0:Slide) hd] with u hu
  have cf : ContinuousAt (fun z => atOffset F a z u) y :=
    (fr (show a y + u ∈ ball (a y) r by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      linarith [mem_ball_zero_iff.mp hu,show d ≤ r/2 from min_le_left ..])).continuousAt.comp
        (f := fun z => a z + u) (ca.add continuousAt_const)
  have cg : ContinuousAt (fun z => atOffset G b z u) y :=
    (gs (show b y + u ∈ ball (b y) s by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      linarith [mem_ball_zero_iff.mp hu,show d ≤ s/2 from min_le_right ..])).continuousAt.comp
        (f := fun z => b z + u) (cb.add continuousAt_const)
  by_contra bad
  obtain ⟨z,eq,ha,hb,ne⟩ := (near.and_eventually
    ((ca.eventually (ball_mem_nhds _ hd)).and
      ((cb.eventually (ball_mem_nhds _ hd)).and ((cf.sub cg).eventually_ne (sub_ne_zero.mpr bad))))).exists
  apply ne
  apply sub_eq_zero.mpr
  exact ((uniform (f := F) (c := a) (min_le_left ..) (fun _ hw => fr hw) ha).eqOn_of_preconnected_of_eventuallyEq
    (uniform (f := G) (c := b) (min_le_right ..) (fun _ hw => gs hw) hb)
    (convex_ball _ _).isPreconnected (mem_ball_self hd) eq hu)

namespace Window
variable (w : Window p h S x U N g a)
include w

theorem visits (n j : ℕ) (bd : j ≤ N+1) (hy : S^[n] x ∈ U) (hz : S^[j] (S^[n] x) ∈ U) :
    (realStep p h)^[j] ∘ atOffset g a (S^[n] x) =ᶠ[𝓝 0] atOffset g a (S^[j] (S^[n] x)) := by
  induction j using Nat.strong_induction_on generalizing n with
  | ind j ih =>
    by_cases zero : j = 0
    · subst j; exact .rfl
    by_cases mid : ∃ i : ℕ, 0 < i ∧ i < j ∧ S^[i] (S^[n] x) ∈ U
    · obtain ⟨i,hi,lt,mem⟩ := mid
      have first := ih i lt n (by omega) hy mem
      have last := ih (j-i) (by omega) (i+n) (by omega) (by rwa [Function.iterate_add_apply])
        (by rwa [Function.iterate_add_apply,← Function.iterate_add_apply S (j-i) i,
          Nat.sub_add_cancel lt.le])
      rw [Function.iterate_add_apply,← Function.iterate_add_apply S (j-i) i,
        Nat.sub_add_cancel lt.le] at last
      filter_upwards [first,last] with u f l
      rw [Function.comp_apply] at f l ⊢
      conv_lhs => rw [← Nat.sub_add_cancel lt.le,Function.iterate_add_apply,f]
      exact l
    · exact w.next n j (by omega) bd hy hz fun i hi lt mem => mid ⟨i,hi,lt,mem⟩

theorem bridge (m : Mesh p h S k) (dense : DenseRange (fun i : ℕ => S^[i] x))
    (j : ℕ) (bd : j ≤ N+1) (hy : y ∈ U) (hz : S^[j] y ∈ U) :
    (realStep p h)^[j] ∘ atOffset g a y =ᶠ[𝓝 0] atOffset g a (S^[j] y) := by
  have c := (m.cont.iterate j).continuousAt (x := y)
  have f : AnalyticAt ℝ ((realStep p h)^[j] ∘ g) (a y) := by
    apply AnalyticAt.comp _ (w.hol y hy)
    rw [w.value y hy]; exact m.hol _ _
  apply limitTranslate (F := (realStep p h)^[j] ∘ g) (G := g) (b := a ∘ S^[j])
    (w.offset _ hy) ((w.offset _ hz).comp c) f (w.hol _ hz)
  apply ((mem_closure_iff_frequently.mp (dense y)).and_eventually
    ((w.opened.eventually_mem hy).and (c.eventually (w.opened.mem_nhds hz)))).mono
  rintro _ ⟨⟨i,rfl⟩,u,v⟩
  exact w.visits i j bd u v

end Window
end ThreeBody.ReturnRows
