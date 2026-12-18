module

public import ThreeBody.PredictionPartial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The real signed series takes a neighborhood of ordinary
physical launches into the positive branch of the reciprocal graph. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set

def liftState (x : Z) := graph (pos x) (vel x)
def Regular (x : Z) := ∀ i j : Body, i ≠ j → 0 < separation (pos x i) (pos x j)

theorem Regular.near {x : Z} (a : Regular x) : ∀ᶠ y in 𝓝 x, Regular y := by
  unfold Regular
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ ne => (ne h).elim
  have c : Continuous (fun y : Z => separation (pos y i) (pos y j)) := by
    unfold separation pos; fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds (a i j h))] with y hy _
  exact hy

theorem Regular.smooth {x : Z} (a : Regular x) : ContDiffAt ℝ 2 liftState x := by
  refine contDiffAt_pi' fun i => ?_
  have b := contDiffAt_pi.mp (regraph_smooth 0 (x := x) a) i
  simpa [Function.comp_def,regraph,inputPoint,scaled,liftState] using
    Complex.reCLM.contDiff.contDiffAt.comp x b

variable {m : Body → ℚ} {h : ℚ} {R : ℝ} {t : ℝ} {x : Z}

theorem path_graph {z : ℝ → Z} (a : Regular x) (init : z 0 = liftState x)
    (dz : ∀ s ∈ Icc (0:ℝ) 1, ‖z s‖ ≤ R ∧ HasDerivAt z (vector m h (z s)) s)
    (ht : t ∈ Icc (0:ℝ) 1) : liftState (z t) = z t ∧ Regular (z t) := by
  have edge (e : Body) : 0 < z t (.inr e) ∧ liftState (z t) (.inr e) = z t (.inr e) := by
    have start : 0 < z 0 (.inr e) := by
      rw [init]
      exact inv_pos.mpr (a (left e) (right e) (by fin_cases e <;> decide))
    have keep {s} (hs : s ∈ Icc (0:ℝ) 1) := path_bias dz e start.ne' hs
    have positive : 0 < z t (.inr e) := by
      by_contra! neg
      have c : ContinuousOn (fun s => z s (.inr e)) (Icc 0 t) :=
        fun s hs => (hasDerivAt_pi.mp (dz s (Icc_subset_Icc_right ht.2 hs)).2
          (.inr e)).continuousAt.continuousWithinAt
      obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' ht.1 c (show (0:ℝ) ∈
        Icc (z t (.inr e)) (z 0 (.inr e)) from ⟨neg,start.le⟩)
      exact (keep (Icc_subset_Icc_right ht.2 hs)).1 eq
    have eq := (keep ht).2
    rw [init,liftState,graph_bias] at eq
    have gap := (sub_eq_zero.mp eq).symm
    change squareGap (z t) e = _ at gap
    refine ⟨positive,?_⟩
    change (Real.sqrt (squareGap (z t) e))⁻¹ = _
    rw [gap,← inv_pow,Real.sqrt_sq (by positivity),inv_inv]
  have fixed : liftState (z t) = z t := by
    funext i
    rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
    · rfl
    · rfl
    · exact (edge e).2
  refine ⟨fixed,fun i j ne => ?_⟩
  have p := (edge (edgeId i j)).1
  rw [← fixed,liftState,reciprocal _ _ _ _ ne] at p
  exact inv_pos.mp p

def physicalFlow (m : Body → ℚ) (h : ℚ) (p : ℝ × Z) :=
  slice m h (p.1,liftState p.2)

def physicalField (m : Body → ℚ) (h : ℚ) (z : Z) : Z :=
  vector m h (liftState z)

def Room (x : Z) (R : ℝ) := Regular x ∧ ‖liftState x‖+1 < R

theorem Room.near (a : Room x R) : ∀ᶠ y in 𝓝 x, Room y R :=
  a.1.near.and ((a.1.smooth.continuousAt.norm.add continuousAt_const).eventually
    (gt_mem_nhds a.2))

theorem Room.smooth (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (physicalFlow m h) (t,x) :=
  (slice_smooth safe ht a.2.le).comp (t,x) (f := fun p : ℝ × Z => (p.1,liftState p.2))
    (contDiffAt_fst.prodMk (a.1.smooth.comp (t,x) (f := Prod.snd) contDiffAt_snd))

theorem Room.graph (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Icc (0:ℝ) 1) :
    liftState (physicalFlow m h (t,x)) = physicalFlow m h (t,x) ∧
      Regular (physicalFlow m h (t,x)) := by
  obtain ⟨z,init,_,arc⟩ := step_arc safe a.2.le
  have eq : physicalFlow m h (t,x) = z t := by
    unfold physicalFlow; rw [← init]; exact slice_eq safe arc ht
  rw [eq]
  exact path_graph (m := m) (h := h) a.1 init arc ht

theorem Room.rate (a : Room x R) (safe : Cell.Safe m h R) (ht : t ∈ Ioo (0:ℝ) 1) :
    fderiv ℝ (physicalFlow m h) (t,x) (1,0) = physicalField m h (physicalFlow m h (t,x)) := by
  have d := ((a.smooth safe (Ioo_subset_Icc_self ht)).differentiableAt
    (by norm_num)).hasFDerivAt
  rw [physicalField,(a.graph safe (Ioo_subset_Icc_self ht)).1]
  exact (d.comp_hasDerivAt t (f := fun r => (r,x)) ((hasDerivAt_id' t).prodMk
    (hasDerivAt_const t x))).unique (slice_rate safe a.2.le ht)

end ThreeBody.PredictionTarget
