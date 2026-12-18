module

public import ThreeBody.EndpointSearch
public import ThreeBody.EndpointPlane
import ThreeBody.EndpointLocal
import ThreeBody.PredictionPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-116. One successful value plan gives a complex ball at the
launch and identifies the actual physical map there. -/
@[expose] public section
namespace ThreeBody.EndpointSquare.Plan
open BlockArc BlockCheck BlockLearn EndpointPlane PredictionTarget Metric Set
open Chart (CZ embed)
open EndpointRelation (start)

def reserve (a : Plan) : ℚ := 1/(4*(8*a.R)^a.N)

noncomputable section
variable {q : Query} {a : Plan}

def center (a : Plan) (q : Query) (k : ℕ) := (realStep q.m (a.h q))^[k] (start q)
def imageAt (a : Plan) (q : Query) (k : ℕ) := (complexStep q.m (a.h q))^[k]

theorem budget_of_test (ok : a.Test q) : a.Budget q :=
  ⟨ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1⟩

theorem room (ok : a.Test q) (k : ℕ) (hk : k < a.N) :
    ‖a.center q k‖+3/2 ≤ (a.R:ℝ) := by
  have g := budget_of_test ok
  have tighten (j : ℕ) (hj : j < a.N) : (a.err j:ℝ) ≤ 1/10 := by
    have e : a.err j ≤ a.err a.N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℚ) ≤ 1/2^a.d)
      exact pow_le_pow_right₀ (by rw [R]; linarith [g.box]) hj.le
    have b : q.tolerance ≤ 1/10 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 10)
      linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := q.p)]
    simpa using (Rat.cast_le (K := ℝ)).mpr ((e.trans g.fine).trans b)
  have fit (j : ℕ) (hj : j < a.N) (h : a.close q j (a.center q j)) :
      ‖a.center q j‖+3/2 ≤ (a.R:ℝ) := by
    rw [close,norm_sub_rev] at h
    linarith [norm_le_norm_sub_add (a.center q j) (a.point q j),a.guarded q ok hj,
      g.radius.1,g.big,tighten j hj]
  apply fit k hk
  induction k with
  | zero => exact a.initial q ok.2.1
  | succ k ih =>
    have lt := Nat.lt_of_succ_lt hk
    have near := ih lt
    rw [center,Function.iterate_succ_apply']
    exact g.advance (step_arc g.safe (x := a.center q k) (by linarith [fit k lt near]))
      ((a.guarded q ok lt).trans (by linarith [g.radius.1,g.big])) near

theorem reserve_pos (ok : a.Test q) : 0 < (a.reserve:ℝ) := by
  have e := zero_lt_one.trans_le (budget_of_test ok).radius.2
  unfold reserve; push_cast; positivity

theorem near (ok : a.Test q) {y : CZ} (hy : dist y (embed (start q)) ≤ (a.reserve:ℝ))
    (k : ℕ) (hk : k ≤ a.N) :
    dist (a.imageAt q k y) (embed (a.center q k)) ≤ 1/4 := by
  have g := budget_of_test ok
  let L := 8*(a.R:ℝ)
  have one : 1 ≤ L := by unfold L; linarith [g.radius.2]
  have lp := zero_lt_one.trans_le one
  have cap (j) (hj : j ≤ a.N) : L^j * (a.reserve:ℝ) ≤ 1/4 := by
    have e : (a.reserve:ℝ) = 1/(4*L^a.N) := by simp [reserve,L]
    rw [e]; field_simp
    exact pow_le_pow_right₀ one hj
  refine le_trans ?_ (cap k hk)
  induction k with
  | zero => rw [pow_zero,one_mul]; exact hy
  | succ k ih =>
    have lt : k < a.N := hk
    have prev := ih lt.le
    let x := embed (a.center q k)
    let F := complexStep q.m (a.h q)
    have fit (w) (hw : w ∈ ball x (1/2)) : ‖w‖+1 ≤ (a.R:ℝ) := by
      rw [mem_ball_iff_norm] at hw
      have b := norm_le_norm_sub_add w x
      rw [show x = embed (a.center q k) from rfl,Chart.norm_embed] at b
      unfold x at hw
      linarith [room ok k lt]
    have diff : DifferentiableOn ℂ F (ball x (1/2)) :=
      fun w hw => (step_analytic g.safe (fit w hw)).differentiableAt.differentiableWithinAt
    have bd (w) (hw : w ∈ ball x (1/2)) : ‖F w‖ ≤ 2*(a.R:ℝ) :=
      EndpointFlight.step_bound g.safe (by linarith [fit w hw])
    have e := schwarz diff bd (y := a.imageAt q k y)
      ((prev.trans (cap k lt.le)).trans_lt (by norm_num))
    rw [show 2*(2*(a.R:ℝ))/(1/2) = L by unfold L; ring] at e
    rw [imageAt,center,Function.iterate_succ_apply',Function.iterate_succ_apply',← step_real,
      pow_succ',mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left prev lp.le)

theorem tube (ok : a.Test q) {y : CZ} (hy : dist y (embed (start q)) ≤ (a.reserve:ℝ))
    (k : ℕ) (hk : k < a.N) : ‖a.imageAt q k y‖+5/4 ≤ (a.R:ℝ) := by
  have e := near ok hy k hk.le
  rw [dist_eq_norm] at e
  have b := norm_le_norm_sub_add (a.imageAt q k y) (embed (a.center q k))
  rw [Chart.norm_embed] at b
  linarith [room ok k hk]

theorem analytic (ok : a.Test q) {y : CZ} (hy : dist y (embed (start q)) ≤ (a.reserve:ℝ)) :
    AnalyticAt ℂ (a.imageAt q a.N) y :=
  iterate_analytic (budget_of_test ok).safe fun k hk => by
    change ‖a.imageAt q k y‖+1 ≤ (a.R:ℝ)
    linarith [tube ok hy k hk]

theorem endpoint (ok : a.Test q) {z : Z} (valid : EndpointDomain.valid z)
    (hz : dist (embed z) (embed (start q)) ≤ (a.reserve:ℝ)) :
    ∃ x v, Spatial.Clip.Arc (EndpointFlight.input q.m z) x v q.T ∧
      a.imageAt q a.N (embed z) = embed (graph (x q.T) (v q.T)) := by
  have g := budget_of_test ok
  let f := realStep q.m (a.h q)
  have bd (k : ℕ) (hk : k < a.N) : ‖f^[k] z‖+5/4 ≤ (a.R:ℝ) := by
    have h := tube ok hz k hk
    rwa [imageAt,iterate_real,Chart.norm_embed] at h
  have all (k : ℕ) (hk : k ≤ a.N) : ‖f^[k] z‖+1 ≤ (a.R:ℝ) := by
    cases k with
    | zero => linarith [bd 0 (by unfold N; positivity)]
    | succ j =>
      have h := bd j hk
      have drift := EndpointDiscovery.lift_drift g.safe
        (η := 1/20) (by linarith [g.safe.small.step]) (x := f^[j] z) (by linarith)
      rw [dist_comm,dist_eq_norm] at drift
      rw [Function.iterate_succ_apply']
      change ‖f (f^[j] z)-f^[j] z‖ ≤ _ at drift
      linarith [norm_le_norm_sub_add (f (f^[j] z)) (f^[j] z)]
  obtain ⟨w,samples,dw⟩ := path_of_iterates g.safe all
  have init : w 0 = z := by simpa using samples 0 (Nat.zero_le _)
  have time : (a.N:ℝ) = 2^a.n := by simp [N]
  rw [time] at dw
  have cont : ContinuousOn w (Icc 0 (2^a.n:ℝ)) :=
    fun _ ht => (dw _ ht).continuousAt.continuousWithinAt
  obtain ⟨B,b⟩ := (isCompact_Icc.image_of_continuousOn cont).isBounded.exists_norm_le
  have bp := (norm_nonneg _).trans (b (w 0) (mem_image_of_mem _ (left_mem_Icc.mpr (by positivity))))
  obtain ⟨x,v,arc,last⟩ := EndpointFlight.of_bound (n := a.n) (T := q.T)
    (m := q.m) (out := f^[a.N] z) ok.1 valid bp (by
      intro y H ht dy start
      have eq := unique_cell (smooth_field (fun i => (q.m i:ℝ)) (a.h q)) ht.1 dy
        (fun t h => dw t (Icc_subset_Icc_right ht.2 h)) (start.trans init.symm)
      rw [eq]
      refine ⟨b _ (mem_image_of_mem _ ht),fun e => ?_⟩
      rw [e,← time]; exact samples _ le_rfl)
  exact ⟨x,v,arc,by rw [imageAt,iterate_real,last]⟩

end
end ThreeBody.EndpointSquare.Plan
