module
public import ThreeBody.BlockStateProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Learn the tangent of the full 21-coordinate lift by running
the state learner on a stencil at the launch. The same mesh and the
same (P) cover every perturbed start; no nearby launch promise. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Setup
open BlockArc BlockCheck Set
variable (c : Setup)

def increment : ℚ := 1/2^(6*c.u+1)
def bump (q : Query) (j : Coord) : Start :=
  launch q c.D + Pi.single j c.increment

structure Batch where
  center : Tree c.Label
  shifted : Coord → Tree c.Label

def batch (q : Query) : c.Batch :=
  ⟨c.build q (launch q c.D),fun j => c.build q (c.bump q j)⟩

def Batch.slope {c : Setup} (a : c.Batch) (key : c.Key) (j : Coord) : ℚ :=
  ((a.shifted j).out key - a.center.out key) / c.increment

def Batch.count {c : Setup} (a : c.Batch) :=
  a.center.calls + ∑ j, (a.shifted j).calls

theorem batch_calls (q : Query) :
    (c.batch q).count ≤ 22 * (1+2*(c.n*(c.b*c.b+c.a*c.b))) := by
  unfold Batch.count batch
  refine (Nat.add_le_add (c.calls q _) (Finset.sum_le_sum fun j _ => c.calls q (c.bump q j))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Coord = 21 from
    (Fintype.card_congr number).trans (Fintype.card_fin _),smul_eq_mul]
  omega

noncomputable section
def stepSize := ulp (6*c.u+1)
theorem step_cast : (c.increment:ℝ) = c.stepSize := by simp [increment,stepSize,ulp]

namespace Data
variable {c} {F : c.Data} {q : Query}

def shifted (F : c.Data) (j : Coord) (t : ℝ) : Z := F.mesh 0 + Pi.single j t

/-- A true derivative bound, on the tiny launch segments only. In
particular there is no derivative assumption on the approximants. -/
structure Variation (F : c.Data) (V : c.Key → Coord → ℝ → ℝ) : Prop where
  deriv : ∀ key j t, t ∈ Icc 0 c.stepSize →
    HasDerivAt (fun r => F.label c.n (F.shifted j r) key) (V key j t) t
  lip : ∀ key j t, t ∈ Icc 0 c.stepSize →
    |V key j t - V key j 0| ≤ F.J * t

theorem offset (j : Coord) (t : ℝ) (i : Coord) :
    |F.shifted j t i - F.mesh 0 i| ≤ |t| := by
  by_cases e : i = j <;> simp [shifted,e]

theorem stencil (h : F.Bounds q) (hu : 0 < c.u) (x : Start) (y : Z)
    (dx : ∀ i, |(x i:ℝ) - y i| ≤ ulp c.D)
    (dy : ∀ i, |y i - F.mesh 0 i| ≤ c.stepSize) (key : c.Key) :
    |((c.build q x).out key:ℝ) - F.label c.n y key| ≤ 2 * ulp (10*c.u) := by
  have bit : ulp c.D ≤ c.stepSize := ulp_anti (by unfold D; omega)
  have start (j) : |(x j:ℝ) - F.mesh 0 j| ≤ ulp (6*c.u) := by
    refine (abs_sub_le _ _ _).trans ((add_le_add ((dx j).trans bit) (dy j)).trans ?_)
    rw [stepSize,ulp,ulp,pow_succ]
    field_simp
    linarith
  have t : F.tube 0 (lift x) := by
    apply (pi_norm_le_iff_of_nonneg (ulp_pos _).le).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact (start j).trans (ulp_anti (by omega))
  have t' : F.tube 0 y := by
    apply (pi_norm_le_iff_of_nonneg (ulp_pos _).le).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact (dy j).trans (ulp_anti (by omega))
  have le : 0+2^c.n ≤ 2^c.n := by simp
  have close : ‖lift x-y‖ ≤ ulp c.D := (pi_norm_le_iff_of_nonneg (ulp_pos _).le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact dx i
  have small := label_lip h le t (enlarged h t') (fun k hk =>
    at_mesh h (by simpa using hk) t') key
  have hj : F.J ≤ 2^F.g := by linarith [h.slack.starts]
  have bound : F.J * (F.J * ‖lift x-y‖) ≤ ulp (10*c.u) := by
    have nn := h.slack.growth
    calc
      _ ≤ 2^F.g * (2^F.g * ulp c.D) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc,← pow_add,ulp,ulp,mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
        have := h.padding
        exact pow_le_pow_right₀ (by norm_num) (by unfold D; omega)
  have cap : envelope (2*c.u) F.g c.n ≤ ulp (10*c.u) :=
    ((enlargedSlack h).tube (by omega)).trans (ulp_anti (by omega))
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ((learned h start key).trans cap)
    (small.trans bound))

theorem state (h : F.Bounds q) (hu : 0 < c.u) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (key : c.Key) :
    |((c.batch q).center.out key:ℝ) - F.label c.n (F.mesh 0) key| ≤ 2 * ulp (10*c.u) :=
  stencil h hu _ _ (by rw [h.initial]; exact launch_error q c.D apart)
    (fun _ => by rw [sub_self,abs_zero]; exact (ulp_pos _).le) key

theorem perturbed (h : F.Bounds q) (hu : 0 < c.u) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (j : Coord) (key : c.Key) :
    |(((c.batch q).shifted j).out key:ℝ) - F.label c.n (F.shifted j c.stepSize) key| ≤
      2 * ulp (10*c.u) := by
  refine stencil h hu (c.bump q j) _ (fun i => ?_) (fun i =>
    (offset j c.stepSize i).trans_eq (abs_of_pos (ulp_pos _))) key
  by_cases e : i = j <;>
    simp [bump,shifted,e,h.initial,step_cast,launch_error q c.D apart]

theorem tangent (h : F.Bounds q) (hu : 0 < c.u) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    {V : c.Key → Coord → ℝ → ℝ} (hv : F.Variation V) (key : c.Key) (j : Coord) :
    |((c.batch q).slope key j:ℝ) - V key j 0| ≤
      4 * ulp (10*c.u) / c.stepSize + F.J * c.stepSize := by
  let f := fun t => F.label c.n (F.shifted j t) key
  have hp : 0 < c.stepSize := ulp_pos _
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f (V key j) hp
    (fun t ht => (hv.deriv key j t ht).continuousAt.continuousWithinAt)
    (fun t ht => hv.deriv key j t (Ioo_subset_Icc_self ht))
  have zero : F.shifted j 0 = F.mesh 0 := by simp [shifted]
  dsimp only [f] at e
  rw [zero,sub_zero] at e
  refine (abs_sub_le _ (V key j t) _).trans (add_le_add ?_
    ((hv.lip key j t (Ioo_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left ht.2.le h.slack.growth)))
  rw [e,Batch.slope,Rat.cast_div,step_cast,Rat.cast_sub,← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (perturbed h hu apart j key)
    (state h hu apart key)).trans (by linarith))

end Data
end
end ThreeBody.BlockLearn.Setup
