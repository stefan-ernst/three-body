module

public import ThreeBody.EndpointDiscovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. Nonvacuity of the same descent and sign tests at every
depth. One trial works on a two-sided neighbourhood of time zero for
each ordinary rational launch and precision. No long-time cost claim. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck PredictionTarget EndpointDomain EndpointForms
open MvPolynomial Set Metric Filter Topology
open EndpointRelation (start)

def cube (a : Answer) (s : ℚ) : Mask := [box s fun i => X i - C (a i)]

private theorem cube_eq (a : Answer) {s : ℚ} (hs : 0 ≤ (s : ℝ)) :
    region (cube a s) = closedBall (EndpointForms.cast a) (s : ℝ) := by
  ext x
  simp only [region,Set.mem_ofPred_eq,cube,List.mem_singleton,exists_eq_left,applies,value,
    box_iff,mem_closedBall,dist_pi_le_iff hs]
  simp [Real.dist_eq,EndpointForms.cast]

def identityPiece : Piece := ⟨[],X⟩

private theorem identity_centers (x : State) : centers [identityPiece] x = {x} := by
  ext u
  have eq : identityPiece.atPoint x = x := by
    funext i
    simp [identityPiece,Piece.atPoint,value]
  simp [centers,eq,show applies identityPiece.patch x by simp [identityPiece,applies]]

def localTrial (a : Answer) (m d : ℕ) (R ε : ℚ) : Trial where
  m := m
  R := R
  order := d
  radius j := ε * 8^j
  fit _ _ := [identityPiece]
  enclose j _ _ _ := cube a (ε * 8^m - ε * 8^j)

private def boxes (a : Answer) (m : ℕ) (ε : ℚ) : Carriers :=
  fun j => closedBall (EndpointForms.cast a) ((ε:ℝ)*8^m - ε*8^j)

private theorem local_enclose (a : Answer) (m d : ℕ) (R ε : ℚ) (he : 0 < (ε : ℝ)) :
    Encloses (localTrial a m d R ε) (boxes a m ε) (fun _ => id) := by
  intro j hj D ps h
  have nn : 0 ≤ ((ε * 8^m - ε * 8^j : ℚ) : ℝ) := by
    push_cast
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj.le) he.le)
  change _ ⊆ region (cube a _) ∧ region (cube a _) ⊆ _
  rw [cube_eq a nn]
  push_cast
  refine ⟨h.trans ?_,Subset.rfl⟩
  have pos : 0 ≤ (ε:ℝ)*8^j := by positivity
  rintro y (hy | ⟨x,hx,dy⟩)
  · rw [boxes,mem_closedBall,pow_succ] at hy
    rw [mem_closedBall]
    linarith
  · rw [boxes,mem_closedBall,pow_succ] at hx
    simp only [id,Trial.r,localTrial,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] at dy
    rw [mem_closedBall]
    linarith [dist_triangle y x (EndpointForms.cast a)]

theorem lift_drift {m : Body → ℚ} {h : ℚ} {R η : ℝ}
    (safe : BlockLearn.Cell.Safe m h R) (bound : |(h:ℝ)| * BlockLearn.Cell.scale m * R^5 ≤ η)
    {x : Z} (room : ‖x‖+1 ≤ R) :
    dist x (realStep m h x) ≤ η := by
  obtain ⟨w,init,finish,dw⟩ := step_arc safe room
  have speedBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖vector m h (w s)‖ ≤ η := by
    have a := safe.small
    refine (pi_norm_le_iff_of_nonneg
      (le_trans (mul_nonneg a.nonneg (pow_nonneg (zero_le_one.trans a.box) _)) bound)).mpr ?_
    intro i
    have eq : vector m h (w s) i = eval (w s) (BlockLearn.Cell.vector m h i) := by
      simp [vector,BlockLearn.Cell.vector,BlockLearn.Cell.map_raw]
    rw [Real.norm_eq_abs,eq]
    apply (CellLie.eval_box safe.1 (dw s hs).1 _).trans
    exact (mul_le_mul (a.size i) (pow_le_pow_right₀ a.box (a.degree i))
      (pow_nonneg (zero_le_one.trans a.box) _) a.nonneg).trans bound
  have move := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dw s hs).2.hasDerivWithinAt) speedBound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,norm_one,mul_one,init,finish,← dist_eq_norm,dist_comm] at move
  exact move

private theorem drift {m : Body → ℚ} {h : ℚ} {R η : ℝ}
    (safe : BlockLearn.Cell.Safe m h R) (bound : |(h:ℝ)| * BlockLearn.Cell.scale m * R^5 ≤ η)
    {x : Z} (room : ‖x‖+1 ≤ R) :
    dist (view x) (view (realStep m h x)) ≤ η := by
  have move := lift_drift safe bound room
  exact (dist_pi_le_iff ((dist_nonneg.trans move))).mpr fun i =>
    (dist_le_pi_dist x (realStep m h x) (Sum.inl i : Coord)).trans move

private theorem space (q : Query) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    {R : ℚ} (hr : ‖start q‖+1 < (R:ℝ)) :
    ∃ s > (0:ℝ), ∀ x : Z, valid x → dist (view x) (view (start q)) < s → ‖x‖+1 ≤ (R:ℝ) := by
  have room : Room (start q) R := by
    refine ⟨?_,hr⟩
    intro i j hij
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast apart i j hij)
  obtain ⟨s,hs,near⟩ := Metric.eventually_nhds_iff.mp room.near
  refine ⟨s,hs,?_⟩
  intro x vx dx
  -- Keep the launch reciprocals while moving the physical coordinates.
  -- Room re-lifts, so no inverse-gap gain is needed in the distance test.
  let z : Z := Sum.elim (view x) (fun i => start q (.inr i))
  have dz : dist z (start q) ≤ dist (view x) (view (start q)) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    rintro (i | i)
    · exact dist_le_pi_dist (view x) (view (start q)) i
    · simp [z]
  have eq : liftState z = x := vx.2
  exact (eq ▸ (near (dz.trans_lt dx)).2.le : ‖x‖+1 ≤ (R:ℝ))

/-- The trial is fixed *before* the signed rational date. Even for
positive depth every new enclosure and every doubling test is used. -/
theorem local_pass (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (m : ℕ) :
    ∃ (d : ℕ) (R ε : ℚ) (δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ →
        let input := { q with T := T }
        Pass input ((localTrial (launch q) m d R ε).build input (seed (launch q))) := by
  obtain ⟨R,hr⟩ := exists_rat_gt (‖start q‖+1)
  have one : 1 ≤ (R:ℝ) := by linarith [norm_nonneg (start q)]
  obtain ⟨s,hs,space⟩ := space q apart hr
  obtain ⟨ε,he,small⟩ := exists_rat_btwn
    (by positivity : (0:ℝ) < min s (1/(100*2^q.p)) / 8^m)
  obtain ⟨width,acc⟩ := lt_min_iff.mp ((lt_div_iff₀ (by positivity)).mp small)
  have rp : 0 < (R:ℝ) := by linarith
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0:ℝ) < (ε:ℝ)/8/R) (by norm_num : (1:ℝ)/2 < 1)
  let f (T : ℝ) := |T / 2^m| * BlockLearn.Cell.scale q.m * (R:ℝ)^5
  have cont : Continuous f := by unfold f; fun_prop
  have good : ∀ᶠ T in 𝓝 (0:ℝ), f T < min (1/20) ((ε:ℝ)/8) :=
    cont.continuousAt.eventually (gt_mem_nhds (by simp [f,he]))
  obtain ⟨δ,hδ,close⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨d,R,ε,δ,by exact_mod_cast he,hδ,?_⟩
  intro T ht
  let input := { q with T := T }
  let t := localTrial (launch q) m d R ε
  let C := boxes (launch q) m ε
  have bound : |(t.h input : ℝ)| * BlockLearn.Cell.scale q.m * (R:ℝ)^5 <
      min (1/20) ((ε:ℝ)/8) := by
    simpa [f,t,Trial.h,localTrial,input] using close (y := (T:ℝ)) (by rwa [Real.dist_eq,sub_zero])
  have safe : BlockLearn.Cell.Safe q.m (t.h input) R :=
    ⟨one,by linarith [(lt_min_iff.mp bound).1]⟩
  have room (x : Z) (vx : valid x) (hx : view x ∈ C 0) : ‖x‖+1 ≤ (R:ℝ) := by
    apply space x vx
    rw [← launch_eq]
    change dist (view x) (EndpointForms.cast (launch q)) ≤ _ at hx
    linarith
  have zero : t.r 0 = (ε:ℝ) := by simp [Trial.r,t,localTrial]
  have g : Margins input t C (fun _ => id) 1 := by
    refine ⟨mass,apart,safe,room,?_,fun _ _ _ _ => rfl,le_rfl,?_,zero.symm ▸ he.le,?_,?_,?_⟩
    · intro x vx hx
      rw [zero]
      exact drift safe (lt_min_iff.mp bound).2.le (room x vx hx)
    · intros; simp
    · intro j _
      simp only [Trial.r,t,localTrial,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,pow_succ]
      exact le_of_eq (by ring)
    · rw [zero]
      change (R:ℝ) * (1 / 2^d) ≤ _
      rw [← one_div_pow,mul_comm]
      exact ((lt_div_iff₀ rp).mp hd).le
    · simpa [Trial.r,t,localTrial,input] using acc.le
  apply g.singleton _ (local_enclose _ _ _ _ _ he)
  · change view (start q) ∈ closedBall (EndpointForms.cast (launch q)) _
    simp [launch_eq,t,localTrial]
  · intro j _ D _ x _
    change (centers [identityPiece] x).Nonempty ∧ ∀ u ∈ centers [identityPiece] x, _
    simp [identity_centers,zero]
    positivity

end ThreeBody.EndpointDiscovery
