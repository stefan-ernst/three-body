module

public import ThreeBody.ReturnShift
import Mathlib.Tactic.Positivity

/-! TB-98. Commute two moving lags. The first limit on fixed visits
does not itself allow moving the base with the lag. The path estimate
supplies that step, including the mixed term. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.ShiftTest.Patch
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Mixed

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {i : Five → ℕ → ℕ} {V : Set M} {G : Five → Z}
  {L : ℝ} (b : Patch S x P B i G V) (m : Mesh p h S k) (R : Rotation S x)
  (paths : ∀ y ∈ V, Links y L) (hl : 1 ≤ L)

include hl

theorem segment {scale : ℕ → ℝ} (links : Links y L) {z : ℕ → M} (t : Tendsto z atTop (𝓝 y))
    (back : AnalyticAt ℝ G (obs P x y)) (read : ∀ᶠ w in 𝓝 y, G (obs P x w) = w.val)
    {u : Five} (lim : Tendsto (fun n => scale n • (obs P x (z n) - obs P x y)) atTop (𝓝 u)) :
    ∃ (γ : ℕ → ℝ → M) (w : ℕ → ℝ → Z) (C : ℝ), 0 < C ∧
      (∀ n, γ n 0 = y) ∧ (∀ n, γ n 1 = z n) ∧
      Tendsto (fun q : ℕ × ℝ => γ q.1 q.2) strip (𝓝 y) ∧
      ∀ᶠ q in strip, HasDerivWithinAt (fun t => (γ q.1 t).val) (w q.1 q.2) (Icc 0 1) q.2 ∧
        ‖scale q.1 • P (w q.1 q.2)‖ ≤ C := by
  have ctrl := strict back.hasStrictFDerivAt
    (((obs_cont P x).tendsto _).comp t) tendsto_const_nhds lim
  let v := fderiv ℝ G (obs P x y) u
  have bd : ∀ᶠ n in atTop, ‖scale n‖ * dist (z n) y ≤ ‖v‖ + 1 := by
    filter_upwards [t.eventually read,
      ctrl.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))] with n hn small
    simp only [Function.comp_apply,hn,read.self_of_nhds,norm_smul,← dist_eq_norm] at small
    exact le_of_lt small
  obtain ⟨T,hT,hit⟩ := eventually_iff_exists_mem.mp (t.eventually links)
  -- Outside the tail only the endpoints matter.
  have ex (n : ℕ) : ∃ (γ : ℝ → M) (w : ℝ → Z), γ 0 = y ∧ γ 1 = z n ∧
      (n ∈ T → ∀ s ∈ Icc (0:ℝ) 1,
        HasDerivWithinAt (fun t => (γ t).val) (w s) (Icc 0 1) s ∧
          ‖w s‖ ≤ L * dist (z n) y) := by
    by_cases h : n ∈ T
    · obtain ⟨γ,w,l,r,d⟩ := hit n h
      exact ⟨γ,w,l,r,fun _ => d⟩
    exact ⟨fun s => if s = 0 then y else z n,0,by simp,by simp,fun e => (h e).elim⟩
  choose γ w left right path using ex
  have pos := zero_lt_one.trans_le hl
  refine ⟨γ,w,‖P‖ * L * (‖v‖+1) + 1,by positivity,left,right,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have lim := (Mixed.start t).dist (tendsto_const_nhds (x := y))
    rw [dist_self] at lim
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using lim.const_mul L)
    apply eventually_prod_principal_iff.mpr
    filter_upwards [hT] with n hn
    intro s hs
    have le := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => (γ n t).val) (f' := w n) (fun t ht => (path n hn t ht).1)
      (fun t ht => (path n hn t (Ico_subset_Icc_self ht)).2) s hs
    rw [left,sub_zero,← dist_eq_norm] at le
    exact le.trans (mul_le_of_le_one_right (by positivity) hs.2)
  apply eventually_prod_principal_iff.mpr
  filter_upwards [bd,hT] with n hn h
  intro s hs
  refine ⟨(path n h s hs).1,?_⟩
  rw [norm_smul]
  calc
    _ ≤ ‖scale n‖ * (‖P‖ * (L * dist (z n) y)) :=
      mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (path n h s hs).2 (norm_nonneg _))) (norm_nonneg _)
    _ = ‖P‖ * L * (‖scale n‖ * dist (z n) y) := by ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

include b m R paths

theorem mixed (hy : y ∈ V) (l : ℕ) (visit : S^[l] x = y) (u v : Five) :
    Tendsto (fun n => scale n • (scale n •
      ((obs P x (S^[i v n + i u n] y) - obs P x (S^[i u n] y)) -
        (obs P x (S^[i v n] y) - obs P x y)))) atTop
      (𝓝 (B (obs P x y) (-(fderiv ℝ (dual B) (obs P x y)
        (B (obs P x y) v) (B (obs P x y) u))))) := by
  have read := (eventually_mem_set.mpr (b.opened.mem_nhds hy)).mono b.read
  obtain ⟨γ,w,C,hc,left,right,src,der⟩ := segment hl (paths y hy) (b.test.arrive R u y)
    (b.back y hy) read (b.inc y hy l visit u)
  have dst : Tendsto (fun q : ℕ × ℝ => S^[i v q.1] (γ q.1 q.2)) strip (𝓝 y) := by
    simpa only [Function.comp_def,Function.uncurry_apply_pair,R.zero,R.shift] using!
      (R.joint.tendsto (x,y)).comp ((Mixed.start (b.test.small v)).prodMk_nhds src)
  let c (n : ℕ) (t : ℝ) := obs P x (γ n t)
  let z (n : ℕ) (t : ℝ) := obs P x (S^[i v n] (γ n t))
  simp only [Function.iterate_add_apply]
  suffices Tendsto (fun n => scale n • (scale n • ((z n 1 - c n 1) - (z n 0 - c n 0))))
      atTop (𝓝 (B (obs P x y) (-(fderiv ℝ (dual B) (obs P x y)
        (B (obs P x y) v) (B (obs P x y) u))))) by
    simpa only [z,c,left,right] using this
  apply difference (w := fun n t => P (w n t)) hc (b.inv y hy) (b.field y hy).continuousAt
    (((obs_cont P x).tendsto y).comp src) (((obs_cont P x).tendsto y).comp dst)
  · simpa only [c,left,right] using b.inc y hy l visit u
  · simpa only [z,c,left] using b.inc y hy l visit v
  filter_upwards [der,src.eventually (b.opened.mem_nhds hy),dst.eventually (b.opened.mem_nhds hy)]
    with q hq e f
  exact ⟨P.hasFDerivAt.comp_hasDerivWithinAt _ (hq.1.sub_const x.val),
    b.along m R _ e f hq.1,undo_right (b.unit _ f),hq.2⟩

theorem symmetry (hy : y ∈ V) (l : ℕ) (visit : S^[l] x = y) (w z : Five) :
    fderiv ℝ (dual B) (obs P x y) w z = fderiv ℝ (dual B) (obs P x y) z w := by
  let A := dual B (obs P x y)
  have eq := tendsto_nhds_unique_of_eventuallyEq (b.mixed m R paths hl hy l visit (A z) (A w))
    (b.mixed m R paths hl hy l visit (A w) (A z)) (Eventually.of_forall fun n => by
      dsimp only
      rw [add_comm (i (A w) n),sub_sub_sub_comm])
  have h := congrArg A eq
  simpa only [A,undo_left (b.unit y hy),undo_right (b.unit y hy),neg_inj] using h

end ThreeBody.ReturnRows.ShiftTest.Patch
