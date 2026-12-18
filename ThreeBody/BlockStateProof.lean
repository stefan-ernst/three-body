module
public import ThreeBody.BlockState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-horizon state learner, specialized from the abstract
trace theorem. No child accuracy, good-start or label fit hypothesis. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Setup.Data
open BlockArc BlockCheck MvPolynomial
variable {c : Setup} {q : Query} {F : c.Data}

theorem norm_entry {z : Z} {r : ℝ} (h : ‖z‖ ≤ r) (j : Coord) : |z j| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans h

def model (h : F.Bounds q) : Model (c.program q) c.Key where
  a := c.a
  n := c.n
  mesh := F.mesh
  view := fun z key => z key
  endpoint := fun j => ([],none,j)
  finish := fun _ _ => rfl
  dummy := fun _ => Rat.cast_zero
  rounding := by
    intro x s key
    simp only [program,cache_eq]
    exact interpolate_error _ _ _ _ _
  ideal := fun k x => F.label k (lift x)
  approx := fun k u => functional c.deg (common h k u).choose
  τ := ulp (6*(2*c.u))
  M := F.M
  J := F.J
  radius := fun k => envelope c.u F.g (2*c.n-k)
  err := envelope (2*c.u) F.g
  split := fun k => F.factor * envelope (2*c.u) F.g (k-1)

variable (h : F.Bounds q)
include h

theorem nearby {i k : ℕ} {x : Start} (near : (model h).Near k i x) :
    F.tube i (lift x) := by
  have le := (pi_norm_le_iff_of_nonneg (Slack.positive c.u F.g (2*c.n-k)).le
    (x := lift x - F.mesh i)).mpr (fun j => by rw [Real.norm_eq_abs]; exact near.2 j)
  exact le.trans ((h.slack.tube (by omega)).trans (ulp_anti (by omega)))

theorem fits {k i : ℕ} {x : Start} (near : (model h).Near k i x) (key : c.Key) :
    |(model h).approx k key (realRow ((c.program q).row x)) - (model h).ideal k x key| ≤
      (model h).τ := by
  have hx := nearby h near
  have box := h.box i ((Nat.le_add_right ..).trans near.1) _ hx
  have e := (common h k key).choose_spec
  change |functional c.deg _ (realRow (unitRow (features c.box c.deg (c.clip x)))) -
    F.label k (lift x) key| ≤ _
  rw [c.clip_eq box,inside box,eval_features e.1.1]
  exact e.2 i near.1 _ hx

theorem leaf_close {i : ℕ} {x : Start} (near : (model h).Near 0 i x) :
    (model h).Close 0 x ((c.program q).leaf x) ((model h).err 0) := by
  have lt : i < 2^c.n := near.1
  obtain ⟨z,law,taylor⟩ := h.cell i lt _ (nearby h near)
  rw [show (c.program q).leaf x = c.leaf q x from
    congrArg (c.leaf q) (c.clip_eq (h.box i lt.le _ (nearby h near)))]
  rintro ⟨w,_|j,l⟩
  · exact (Cell.endpoint_error law c.D c.D l).trans (h.tail.trans (Slack.base 0))
  · change |(chop c.D (Cell.table q.m (c.step q) x c.D j.val l):ℝ) -
        eval (F.flow 0 (lift x)) (F.localPoly j l)| ≤ envelope (2*c.u) F.g 0
    rw [h.origin,← taylor,← Cell.coefficients law c.D l j.val (Nat.le_of_lt_succ j.isLt)]
    exact (chop_error ..).trans ((ulp_anti (by unfold D; omega : 6*(2*c.u) ≤ c.D)).trans
      (Slack.base 0))

theorem label_lip {i k : ℕ} {x y : Z} (hk : i+2^k ≤ 2^c.n)
    (hx : F.tube i x) (hy : F.zone i y)
    (inside : ∀ t ≤ 2^k, F.zone (i+t) (F.flow t y)) (key : c.Key) :
    |F.label k x key - F.label k y key| ≤ F.J * (F.J * ‖x-y‖) := by
  rcases key with ⟨w,s,j⟩
  have ht := c.length_le k w s
  have hi := (Nat.add_le_add_left ht i).trans hk
  have e := h.observe_lip _ hi s _ _ (at_mesh h hi hx) (inside _ ht)
  exact norm_entry (e.trans (mul_le_mul_of_nonneg_left
    (h.lip _ _ hi _ _ (enlarged h hx) hy) h.slack.growth)) j

theorem merge {i k : ℕ} {x y : Start} {l r : c.Label}
    (parent : (model h).Near (k+1) i x) (right : (model h).Near k (i+2^k) y)
    (mid : ∀ j, |(y j:ℝ) - (model h).ideal k x ((model h).endpoint j)| ≤
      ulp c.D + (model h).err k)
    (cl : (model h).Close k x l ((model h).err k))
    (cr : (model h).Close k y r ((model h).err k)) :
    (model h).Close (k+1) x (c.join l r) ((model h).split (k+1)) := by
  let e := envelope (2*c.u) F.g k
  let z := F.flow (2^k) (lift x)
  have hx := nearby h parent
  have hy := nearby h right
  have len : i+2^k+2^k ≤ 2^c.n := right.1
  have edge : i+2^k ≤ 2^c.n := (Nat.le_add_right ..).trans len
  have close : ‖lift y-z‖ ≤ 2*e := by
    have pe : 0 < e := Slack.positive ..
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have a := mid j
    change |(y j:ℝ) - F.flow (ticks 1 k []) (lift x) j| ≤ ulp c.D + e at a
    rw [last] at a
    rw [Real.norm_eq_abs]
    have u : ulp c.D ≤ e :=
      (ulp_anti (by unfold D; omega : 6*(2*c.u) ≤ c.D)).trans (Slack.base k)
    exact a.trans (by linarith)
  have interior (t : ℕ) (ht : t ≤ 2^k) : F.zone (i+2^k+t) (F.flow t z) := by
    unfold z
    rw [← h.semi i _ _ (by omega) _ hx,Nat.add_assoc]
    exact at_mesh h (by omega) hx
  rintro ⟨w,s,j⟩
  have pe := Slack.positive (2*c.u) F.g k
  change |((c.join l r (w,s,j)):ℝ) - F.label (k+1) (lift x) (w,s,j)| ≤ F.factor * e
  simp only [join,label,ticks]
  split
  · have eq := h.semi i (2^k) _ (Nat.add_le_add_left (c.length_le k w.tail s) _ |>.trans len)
      _ hx
    rw [eq]
    have dist := label_lip h len hy (at_mesh h edge hx) interior (w.tail,s,j)
    refine (abs_sub_le _ _ _).trans ((add_le_add (cr (w.tail,s,j)) dist).trans ?_)
    have pos := h.slack.growth
    change e + F.J * (F.J * ‖lift y - z‖) ≤ _
    calc
      _ ≤ e + F.J * (F.J * (2*e)) := by gcongr
      _ = _ := by rw [factor]; ring
  · rw [Nat.zero_add]
    exact (cl (w.tail,s,j)).trans (le_mul_of_one_le_left pe.le
      (by unfold factor; nlinarith [sq_nonneg F.J]))

theorem local_estimates : (model h).Local := by
  refine ⟨h.slack.size,?_,fun _ _ _ near => fits h near,?_,fun _ _ near => leaf_close h near,
    ?_,fun _ _ _ _ _ _ near right mid cl cr => merge h near right mid cl cr,
    fun k _ => Slack.mono (Nat.sub_le_sub_left (Nat.le_succ k) _),?_,
    fun k _ => (enlargedSlack h).joined k,fun k _ =>
      (enlargedSlack h).hit k c.D (by unfold D; omega)⟩
  · intro k key j
    have bd := dummy_bound (common h (k+1) key).choose_spec.1 j
    have t := div_le_div_of_nonneg_right bd (by positivity : (0:ℝ) ≤ 2^c.a)
    rw [a,dummy_scale] at t
    exact t.trans (le_add_of_nonneg_left (mul_nonneg h.slack.split (Slack.positive ..).le))
  · intro k i x near key
    have len : i+2^(k+1) ≤ 2^c.n := near.1
    have le := (Nat.add_le_add_left (c.length_le (k+1) key.1 key.2.1) i).trans len
    have b := h.compact _ le key.2.1 _ (at_mesh h le (nearby h near)) key.2.2
    have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.le_add_left ..).trans len)
    have cap := ((enlargedSlack h).joined k).trans
      (((enlargedSlack h).tube (by omega)).trans (ulp_le_one _))
    exact (add_le_add le_rfl cap).trans b
  · intro k i x near j
    have len : i+2^(k+1) ≤ 2^c.n := near.1
    rw [pow_succ] at len
    change |F.flow (ticks 1 k []) (lift x) j - F.mesh (i+2^k) j| ≤ _
    rw [last]
    have a := moves h (show i+2^k ≤ 2^c.n by omega) (nearby h near)
    have d : ‖lift x - F.mesh i‖ ≤ (model h).radius (k+1) :=
      (pi_norm_le_iff_of_nonneg (Slack.positive ..).le).mpr
        fun j => by rw [Real.norm_eq_abs]; exact near.2 j
    exact norm_entry (a.trans (mul_le_mul_of_nonneg_left d h.slack.growth)) j
  · intro k hk
    have e : envelope (2*c.u) F.g k ≤ envelope c.u F.g k :=
      mul_le_mul_of_nonneg_left (ulp_anti (by omega)) (by positivity)
    exact (add_le_add (add_le_add le_rfl e) le_rfl).trans (h.slack.room hk)

/-- The approximants and real trajectory are absent from `build`.
The conclusion controls every Taylor entry at once. -/
theorem learned {x : Start} (start : ∀ j, |(x j:ℝ) - F.mesh 0 j| ≤ ulp (6*c.u)) :
    ∀ key, |((c.build q x).out key:ℝ) - F.label c.n (lift x) key| ≤
      envelope (2*c.u) F.g c.n := by
  exact (Model.certified (local_estimates h) x
    (fun j => (start j).trans (Slack.base _))).2.1

end ThreeBody.BlockLearn.Setup.Data
