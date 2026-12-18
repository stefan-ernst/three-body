module

public import ThreeBody.EndpointHullAffine
public import ThreeBody.EndpointLocal
public import ThreeBody.EndpointLaunchRoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nonvacuity at every depth and ordinary spatial launch.
The radius, jet order, features and cap are fixed before choosing
the signed date. The interval can shrink with depth and precision. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull.Affine
open BlockArc BlockCheck EndpointDomain PredictionTarget Filter Topology
open BlockLearn (ulp ulp_pos ulp_anti ulp_le_one)
open EndpointForms (launch)

def radius (B m : ℕ) := B + 10*m + 10
def bits (p m j : ℕ) := p + 12 + 10*(m-j)
def order (B m p : ℕ) := radius B m + bits p m 0 + 2
def level (B m j : ℕ) : ℝ := 2^(B+10*(m-j))
def targets (B m p : ℕ) : Targets := fun k =>
  tube (radius B m) k.2 (if k.2 then ulp (bits p m k.1) else level B m k.1)

variable {B m p j : ℕ}

private theorem down (lt : j < m) : level B m j = 1024 * level B m (j+1) := by
  rw [level,level,show B+10*(m-j) = 10+(B+10*(m-(j+1))) by omega,pow_add]
  norm_num

private theorem up (lt : j < m) :
    ulp (bits p m (j+1)) = 1024 * ulp (bits p m j) := by
  rw [ulp,ulp,show bits p m j = 10 + bits p m (j+1) by unfold bits; omega,pow_add]
  field_simp
  norm_num

private theorem spare (B m j : ℕ) : 259*level B m j + 1 ≤ 2^radius B m := by
  have lower : 1 ≤ level B m j := one_le_pow₀ (by norm_num)
  have le : level B m j ≤ (2:ℝ)^(B+10*m) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [radius,pow_add _ _ 10]
  linarith

private theorem height (B m p j : ℕ) :
    2*(2:ℝ)^radius B m ≤ 2^order B m p * ulp (bits p m j) := by
  rw [ulp,← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,← pow_succ',← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold order bits; omega)

private theorem travel {q : Query} {r t : ℕ} {h : ℚ} {ε : ℝ}
    (safe : BlockLearn.Cell.Safe q.m h (2^r))
    (slow : |(h:ℝ)| * BlockLearn.Cell.scale q.m * ((2:ℝ)^r)^5 ≤ ε / 2)
    (tail : (2:ℝ)^r * (1/2^t) ≤ ε / 4) {x y : Z} (room : ‖x‖+1 ≤ 2^r)
    (near : ∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
      (BlockLearn.Cell.poly q.m h l i)) - y i| ≤ (2:ℝ)^r * (1/2^t)) :
    ‖y-x‖ ≤ ε := by
  have move := lift_drift safe slow room
  have nn : 0 ≤ ε := by linarith [dist_nonneg (x := x) (y := realStep q.m h x)]
  apply (pi_norm_le_iff_of_nonneg nn).mpr
  intro i
  let z := realStep q.m h x
  let w := ∑ l ∈ Finset.range (t+1), MvPolynomial.eval x (BlockLearn.Cell.poly q.m h l i)
  have dy : |w-y i| ≤ ε/4 := (near i).trans tail
  have dz : |w-z i| ≤ ε/4 := by
    apply le_trans _ tail
    simpa only [w,z,← BlockLearn.Cell.coeff_poly,ulp] using
      (safe.expansion (step_arc safe room)).tail i t
  have dx := (dist_le_pi_dist x z i).trans move
  rw [Real.dist_eq] at dx
  rw [Pi.sub_apply,Real.norm_eq_abs]
  linarith [abs_sub_comm w (y i),abs_sub_comm (x i) (z i),
    abs_sub_le (y i) w (z i),abs_sub_le (y i) (z i) (x i)]

theorem margin (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (init : ‖EndpointRelation.start q‖ ≤ 2^B)
    (slow : |((q.T / 2^m : ℚ):ℝ)| * BlockLearn.Cell.scale q.m * ((2:ℝ)^radius B m)^5 ≤
      min (1/20) (ulp (bits q.p m 0) / 2)) :
    Margin (grid m (radius B m) (order B m q.p) 0 (order B m q.p))
      (targets B m q.p) q (launch q) := by
  let r := radius B m
  let t := order B m q.p
  let c := grid m r t 0 t
  let U := targets B m q.p
  have safe : BlockLearn.Cell.Safe q.m (q.T / 2^m) ((2:ℝ)^r) :=
    ⟨one_le_pow₀ (by norm_num),by unfold r; linarith [(le_min_iff.mp slow).1]⟩
  have dom (j) {x} (hx : D c U j x) : ‖x‖ ≤ 259*level B m j := by
    have bd := height B m q.p j
    have le : ulp (bits q.p m j) ≤ level B m j :=
      (ulp_le_one _).trans (one_le_pow₀ (by norm_num))
    exact control (l := false) (x := x) (y := x) ((ulp_pos _).trans_le le)
      (bd.trans (mul_le_mul_of_nonneg_left le (by positivity))) hx.2
  have rel (j) {x y} (h : S c U j x y) : ‖y-x‖ ≤ 259*ulp (bits q.p m j) :=
    control (l := true) (x := x) (y := y) (ulp_pos _) (height B m q.p j) h.2
  have inside (j) {x : Z} (h : ‖x‖ ≤ level B m j) : U (j,false) x x := by
    have b : ‖x‖ ≤ 2^r := by unfold r; linarith [spare B m j,norm_nonneg x]
    exact ⟨b,b,h⟩
  have linkIn (j) {x y : Z} (hx : ‖x‖+1 ≤ 2^r) (dy : ‖y-x‖ ≤ ulp (bits q.p m j)) :
      U (j,true) x y := by
    refine ⟨by linarith,?_,dy⟩
    have tri : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub y x 0
    linarith [ulp_le_one (bits q.p m j)]
  have room (j) {x} (hx : D c U j x) : ‖x‖+1 ≤ 2^r :=
    (add_le_add_left (dom j hx) 1).trans (spare B m j)
  refine ⟨mass,apart,?_,fun _ _ _ h => unit h,inside m ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using safe
  · simpa [level] using init
  · intro x hx
    simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using room 0 hx
  · intro j lt x hx
    apply inside
    rw [down (m := m) lt]
    linarith [dom _ hx,norm_nonneg x]
  · intro j lt x y hx hy
    apply inside
    rw [down (m := m) lt]
    have tri : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub y x 0
    have one : 1 ≤ level B m (j+1) := one_le_pow₀ (by norm_num)
    linarith [dom _ hx,rel _ hy,ulp_le_one (bits q.p m j)]
  · intro j lt x y w hx hy hw
    apply linkIn _ (room _ hx)
    rw [up (m := m) lt]
    linarith [rel _ hy,rel _ hw,norm_sub_le_norm_sub_add_norm_sub w y x,ulp_pos (bits q.p m j)]
  · intro x y hx _ near
    apply linkIn 0 (room 0 hx)
    apply travel (q := q) (t := t) safe (le_min_iff.mp slow).2 _ (room 0 hx)
    · simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using near
    · unfold t r order ulp
      rw [pow_add _ _ 2,pow_add _ (radius B m)]
      field_simp
      norm_num
  · intro y hy i
    have e : (launch q i : ℝ) = EndpointRelation.start q (.inl i) :=
      congrFun (EndpointForms.launch_eq q) i
    rw [e]
    apply ((norm_le_pi_norm (y - EndpointRelation.start q) (.inl i)).trans (rel m hy)).trans
    simp only [bits,Nat.sub_self,mul_zero,add_zero,ulp,pow_add]
    field_simp
    norm_num

theorem local_margin (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (m : ℕ) :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧ ∀ T : ℚ, |(T:ℝ)| < δ →
      let input := {q with T := T}
      let a := order B m q.p
      Margin (grid m (radius B m) a 0 a) (targets B m q.p) input (launch q) ∧
      (∀ i, BlockLearn.Bits a (launch q i)) ∧ Witness input a := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ‖EndpointRelation.start q‖ (by norm_num : (1:ℝ) < 2)
  let B := b + BlockLearn.Binary.query.len q
  have init : ‖EndpointRelation.start q‖ ≤ 2^B :=
    hb.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
  let f (T : ℝ) := |T / 2^m| * BlockLearn.Cell.scale q.m * ((2:ℝ)^radius B m)^5
  have cont : Continuous f := by unfold f; fun_prop
  have small : ∀ᶠ T in 𝓝 (0:ℝ), f T < min (1/20) (ulp (bits q.p m 0) / 2) :=
    cont.continuousAt.eventually (gt_mem_nhds (by simp [f,ulp_pos]))
  obtain ⟨δ,hδ,close⟩ := Metric.eventually_nhds_iff.mp small
  refine ⟨B,δ,hδ,?_⟩
  intro T ht input a
  have bound : |((T / 2^m : ℚ):ℝ)| * BlockLearn.Cell.scale q.m * ((2:ℝ)^radius B m)^5 ≤
      min (1/20) (ulp (bits q.p m 0) / 2) := by
    simpa [f] using (close (y := (T:ℝ)) (by rwa [Real.dist_eq,sub_zero])).le
  have h := margin (B := B) (m := m) input mass apart init bound
  have fields (i) : BlockLearn.Bits a (launch q i) :=
    (OneStage.fields q i).mono (by unfold a order radius B; omega)
  refine ⟨h,fields,a,le_rfl,m,?_,radius B m,?_,a,le_rfl,0,Nat.zero_le _,_,_,h,fields⟩ <;>
    unfold a order radius <;> omega

end ThreeBody.EndpointDiscovery.Hull.Affine
