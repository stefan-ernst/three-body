module

public import ThreeBody.EndpointDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. Compare the polynomial test to a ball about the exact
signed cell map, with the same domains, links, radius and answer.
The exact map is used for semantics only. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDomain
open BlockArc BlockCheck BlockLearn PredictionTarget
open EndpointRelation (start)

def noise (c : Data) : ℝ := 3 * ((c.R:ℝ) * ulp c.order) / 4

structure Robust (q : Query) (c : Data) : Prop extends Tests q c where
  ball : ∀ x y, domain c 0 x → valid y →
    dist (realStep q.m (step q c) x) y ≤ noise c → link c 0 x y

variable {q : Query} {c : Data} {x : Z}

theorem Pass.robust (a : Pass q c) : Robust q c := by
  refine ⟨a.toTests,fun x y hx vy dy => a.base x y hx vy fun i => ?_⟩
  have err := a.small.quarter (step_arc a.small (a.room x hx)) i c.order
  have near := (dist_pi_le_iff (dist_nonneg.trans dy)).mp dy i
  rw [Real.dist_eq] at near
  unfold noise at near
  change |jet q c x i - y i| ≤ (c.R:ℝ) * ulp c.order
  apply (abs_sub_le _ (realStep q.m (step q c) x i) _).trans
  unfold jet
  linarith only [err,near]

/-- The center of the ball is a genuine endpoint on the positive
reciprocal graph. Thus the disturbance condition is never vacuous. -/
theorem Robust.center (a : Robust q c) (hx : domain c 0 x) :
    let y := realStep q.m (step q c) x
    Cell.Arc q.m (step q c) c.R x y ∧ valid y ∧ link c 0 x y := by
  intro y
  have arc := step_arc a.small (a.room x hx)
  have vy : valid y := by
    obtain ⟨z,init,finish,dz⟩ := arc
    have g := path_graph (m := q.m) (h := step q c) hx.1.1
      (init.trans hx.1.2.symm) dz (Set.right_mem_Icc.mpr zero_le_one)
    rw [finish] at g
    exact g.symm
  have r := zero_le_one.trans a.small.1
  refine ⟨arc,vy,a.ball _ _ hx vy ?_⟩
  change dist y y ≤ _
  rw [dist_self,noise,ulp]
  positivity

theorem Robust.raise (a : Robust q c) {n : ℕ} (lt : c.order < n) :
    Pass q {c with order := n} := by
  have t := a.toTests
  refine ⟨⟨t.mass,t.apart,t.launch,t.small,t.room,t.nest,t.middle,t.double,t.last⟩,?_⟩
  intro x y hx vy dy
  have half : ulp n ≤ ulp c.order / 2 := by
    apply (ulp_anti (show c.order+1 ≤ n from lt)).trans
    rw [ulp,ulp,pow_succ,div_div]
  have r := zero_le_one.trans a.small.1
  have le := mul_le_mul_of_nonneg_left half r
  have nn := mul_nonneg r (ulp_pos c.order).le
  apply a.ball _ _ hx vy
  refine (dist_pi_le_iff (by unfold noise; positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  have err := a.small.quarter (a.center hx).1 i n
  let j := jet q {c with order := n} x i
  change |j - realStep q.m (step q c) x i| ≤ _ at err
  have near : |j - y i| ≤ (c.R:ℝ) * ulp n := dy i
  apply (abs_sub_le _ j _).trans
  rw [abs_sub_comm _ j,noise]
  linarith only [near,err,le,nn]

theorem Pass.raise (a : Pass q c) {n : ℕ} (le : c.order ≤ n) :
    Pass q {c with order := n} := by
  rcases le.eq_or_lt with eq | lt
  · subst n; exact a
  · exact a.robust.raise lt

/-- Regardless of block length, the last cell alone supplies the
whole ball. The first half is taken at its exact center. -/
theorem Robust.block_ball (a : Robust q c) (j : ℕ) (hj : j ≤ top c) (hx : domain c j x) :
    let y := (realStep q.m (step q c))^[2^j] x
    link c j x y ∧ ∀ z, valid z → dist y z ≤ noise c → link c j x z := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero,Function.iterate_one]
    exact ⟨(a.center hx).2.2,fun z => a.ball x z hx⟩
  | succ j ih =>
    have lt : j < top c := hj
    rw [pow_succ,mul_two,Function.iterate_add_apply]
    have left := (ih lt.le (a.nest j lt _ hx)).1
    obtain ⟨right,ball⟩ := ih lt.le (a.middle j lt _ _ hx left)
    exact ⟨a.double j lt _ _ _ hx left right,fun z vz dz =>
      a.double j lt _ _ _ hx left (ball z vz dz)⟩

/-- A necessary neighborhood about every midpoint, including starts
admitted by the certificate but not reached from the launch. -/
theorem Pass.middle_ball (a : Pass q c) {j : ℕ} (lt : j < top c)
    (hx : domain c (j+1) x) :
    let y := (realStep q.m (step q c))^[2^j] x
    valid y ∧ ∀ z, valid z → dist y z ≤ noise c → domain c j z := by
  obtain ⟨first,ball⟩ := a.robust.block_ball j lt.le (a.nest j lt _ hx)
  exact ⟨first.1,fun z vz dz => a.middle j lt _ _ hx (ball z vz dz)⟩

/-- Every independently disturbed sequence of `2^j` exact cells
obeys the shared relation. No arc or intermediate membership is
postulated: every start has room for a genuine signed cell. -/
theorem Robust.covers (a : Robust q c) (j : ℕ) (hj : j ≤ top c) (z : ℕ → Z)
    (hx : domain c j (z 0))
    (h : ∀ k < 2^j, valid (z (k+1)) ∧
      dist (realStep q.m (step q c) (z k)) (z (k+1)) ≤ noise c) :
    (∀ k < 2^j, domain c 0 (z k) ∧
      Cell.Arc q.m (step q c) c.R (z k) (realStep q.m (step q c) (z k))) ∧
    link c j (z 0) (z (2^j)) := by
  induction j generalizing z with
  | zero =>
    rw [pow_zero] at h ⊢
    refine ⟨fun k hk => ?_,a.ball _ _ hx (h 0 zero_lt_one).1 (h 0 zero_lt_one).2⟩
    obtain rfl : k = 0 := by omega
    exact ⟨hx,(a.center hx).1⟩
  | succ j ih =>
    have ht : j < top c := hj
    rw [pow_succ,mul_two] at h ⊢
    obtain ⟨l,first⟩ := ih ht.le z (a.nest j ht _ hx) (fun k hk => h k (by omega))
    have mid := a.middle j ht _ _ hx first
    obtain ⟨r,last⟩ := ih ht.le (fun k => z (2^j+k)) mid
      (fun k hk => h (2^j+k) (Nat.add_lt_add_left hk _))
    refine ⟨fun k hk => ?_,a.double j ht _ _ _ hx first last⟩
    by_cases early : k < 2^j
    · exact l k early
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
      exact r k (by omega)

theorem Pass.disturbed (a : Pass q c) (z : ℕ → Z) (init : z 0 = start q)
    (h : ∀ k < 2^top c, valid (z (k+1)) ∧
      dist (realStep q.m (step q c) (z k)) (z (k+1)) ≤ noise c) :
    (∀ k < 2^top c, ‖z k‖+1 ≤ (c.R:ℝ)) ∧
    ∀ i, |z (2^top c) (.inl i) - (c.answer i:ℝ)| ≤ 1/(10*2^q.p) := by
  obtain ⟨starts,last⟩ := a.robust.covers _ le_rfl z (init.symm ▸ a.launch) h
  rw [init] at last
  exact ⟨fun k hk => a.room _ (starts k hk).1,a.last _ last⟩

end ThreeBody.EndpointDomain
