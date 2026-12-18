module

public import ThreeBody.EndpointConstruction
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R20a §4. Put a compact ordinary arc in cell time and obtain one
common open collar with a finite one-step gain. Proof witnesses only. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck PredictionTarget Set Metric Spatial.Clip
open EndpointForms (State view)
open EndpointRelation (start)

def physicalStep (q : Query) (m : ℕ) (x : State) :=
  view (realStep q.m (q.T / 2^m) (inflate x))

def tube (z : ℝ → State) (N d : ℝ) : Set State :=
  {x | ∃ s ∈ Icc 0 N, dist x (z s) ≤ d}

structure Track (q : Query) where
  m : ℕ
  R : ℚ
  z : ℝ → State
  d : ℝ
  K : ℝ
  pos : 0 < d
  one : 1 ≤ K
  small : BlockLearn.Cell.Safe q.m (q.T / 2^m) R
  initial : z 0 = view (start q)
  room : ∀ x ∈ tube z (2^m) d, Regular (inflate x) ∧ ‖inflate x‖+1 ≤ (R:ℝ)
  lip : ∀ x ∈ tube z (2^m) d, ∀ y ∈ tube z (2^m) d,
    dist (physicalStep q m x) (physicalStep q m y) ≤ K * dist x y
  advance : ∀ s : ℝ, 0 ≤ s → s+1 ≤ 2^m → physicalStep q m (z s) = z (s+1)

namespace Track
variable {q : Query}

def pad (x : State) : Z := Sum.elim x (fun _ => 0)

private theorem smooth {m : ℕ} {R : ℝ} (safe : BlockLearn.Cell.Safe q.m (q.T / 2^m) R)
    {x : State} (room : PredictionTarget.Room (pad x) R) :
    ContDiffAt ℝ 1 (physicalStep q m) x := by
  have input : ContDiff ℝ 2 (fun y : State => ((1:ℝ),pad y)) := by
    apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    rintro (i | i)
    · exact contDiff_apply ℝ (fun _ => ℝ) i
    · exact contDiff_const
  have output : ContDiff ℝ 2 view := contDiff_pi.mpr fun i =>
    contDiff_apply ℝ (fun _ : Coord => ℝ) (.inl i)
  have eq : physicalStep q m = fun y =>
      view (physicalFlow q.m (q.T / 2^m) (1,pad y)) := by
    funext y
    rw [physicalFlow,slice_one]
    rfl
  rw [eq]
  exact (output.contDiffAt.comp x ((room.smooth safe (right_mem_Icc.mpr zero_le_one)).comp
    x (f := fun y => ((1:ℝ),pad y)) input.contDiffAt)).of_le (by norm_num)

private theorem collar {m : ℕ} {R : ℝ} (safe : BlockLearn.Cell.Safe q.m (q.T / 2^m) R)
    {z : ℝ → State} (cont : ContinuousOn z (Icc 0 (2^m)))
    (room : ∀ s ∈ Icc (0:ℝ) (2^m), PredictionTarget.Room (pad (z s)) R) :
    ∃ d K : ℝ, 0 < d ∧ 1 ≤ K ∧
      (∀ x ∈ tube z (2^m) d, Regular (inflate x) ∧ ‖inflate x‖+1 ≤ R) ∧
      ∀ x ∈ tube z (2^m) d, ∀ y ∈ tube z (2^m) d,
        dist (physicalStep q m x) (physicalStep q m y) ≤ K * dist x y := by
  have pc : Continuous pad := by
    apply continuous_pi
    rintro (i | i)
    · exact continuous_apply _
    · exact continuous_const
  let U := {x | PredictionTarget.Room (pad x) R}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    pc.continuousAt.eventually (PredictionTarget.Room.near hx)
  have compact := isCompact_Icc.image_of_continuousOn cont
  obtain ⟨d,hd,sub⟩ := compact.exists_cthickening_subset_open op
    (by rintro _ ⟨s,hs,rfl⟩; exact room s hs)
  let S := cthickening d (z '' Icc 0 (2^m))
  have inside : tube z (2^m) d ⊆ S := by
    rintro x ⟨s,hs,dx⟩
    exact mem_cthickening_of_dist_le x _ _ _ ⟨s,hs,rfl⟩ dx
  have localLip : LocallyLipschitzOn S (physicalStep q m) := by
    intro x hx
    obtain ⟨K,V,hV,hK⟩ := (smooth safe (sub hx)).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
  obtain ⟨K,lip⟩ := localLip.exists_lipschitzOnWith_of_compact compact.cthickening
  refine ⟨d,max 1 (K:ℝ),hd,le_max_left ..,?_,?_⟩
  · intro x hx
    have a : PredictionTarget.Room (pad x) R := sub (inside hx)
    exact ⟨a.1,a.2.le⟩
  · intro x hx y hy
    exact (lip.dist_le_mul x (inside hx) y (inside hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

private theorem fromFlight {rev : Bool} {x v : Path 3}
    (f : Flight (BlockArc.launch q.input rev) x v |(q.T:ℝ)|)
    (sg : |(q.T:ℝ)| * sign rev = (q.T:ℝ)) : Nonempty (Track q) := by
  let w := trace rev x v
  have cont : ContinuousOn w (Icc 0 |(q.T:ℝ)|) :=
    fun t ht => (trace_deriv f ht).continuousAt.continuousWithinAt
  obtain ⟨B,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  obtain ⟨R,hr⟩ := exists_rat_gt (max 1 (B+1))
  obtain ⟨one,big⟩ := max_lt_iff.mp hr
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    (20*|(q.T:ℝ)| * BlockLearn.Cell.scale q.m * (R:ℝ)^5) (by norm_num : (1:ℝ) < 2)
  let h : ℚ := q.T / 2^m
  have safe : BlockLearn.Cell.Safe q.m h R := by
    refine ⟨one.le,?_⟩
    unfold h
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
    field_simp
    linarith
  let r := |(q.T:ℝ)| / 2^m
  let y := fun t : ℝ => w (r*t)
  have date (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2^m)) : r*t ∈ Icc 0 |(q.T:ℝ)| :=
    ⟨mul_nonneg (by unfold r; positivity) ht.1,
      (mul_le_mul_of_nonneg_left ht.2 (by unfold r; positivity : 0 ≤ r)).trans_eq
        (div_mul_cancel₀ _ (by positivity))⟩
  have deriv (t) (ht : t ∈ Icc (0:ℝ) (2^m)) :
      HasDerivAt y (vector q.m h (y t)) t := by
    have e : r * sign rev = (h:ℝ) := by
      unfold h r
      push_cast
      rw [div_mul_eq_mul_div,sg]
    simpa only [y,w,vector,mul_one,smul_smul,e] using!
      (trace_deriv f (date t ht)).scomp t ((hasDerivAt_id' t).const_mul r)
  let z := fun t => view (y t)
  have graphEq (t) : inflate (z t) = y t := rfl
  have cz : ContinuousOn z (Icc (0:ℝ) (2^m)) := by
    have proj : Continuous view := continuous_pi fun _ => continuous_apply _
    exact proj.comp_continuousOn (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
  have room (t) (ht : t ∈ Icc (0:ℝ) (2^m)) : PredictionTarget.Room (pad (z t)) R :=
    ⟨fun i j ij => f.sol.apart _ (date t ht) i j ij,
      lt_of_le_of_lt (add_le_add_left (bound _ (date t ht)) _) big⟩
  obtain ⟨d,K,hd,hK,inside,lip⟩ := collar safe cz room
  refine ⟨⟨m,R,z,d,K,hd,hK,safe,?_,inside,lip,?_⟩⟩
  · simp [z,y,w,trace_start f,start]
  · intro s hs endpt
    rw [physicalStep,graphEq]
    apply congrArg view
    apply step_eq safe (by linarith [bound _ (date s ⟨hs,by linarith⟩)] :
      ‖y s‖ ≤ (R:ℝ))
    refine ⟨fun t => y (s+t),by simp,rfl,?_⟩
    intro t ht
    have dom : s+t ∈ Icc (0:ℝ) (2^m) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨(bound _ (date _ dom)).trans (by linarith),?_⟩
    simpa only [one_smul] using! (deriv _ dom).scomp t ((hasDerivAt_id' t).const_add s)

theorem ofArc {x v : Path 3} (arc : Arc q.input x v q.T) : Nonempty (Track q) := by
  by_cases neg : (q.T:ℝ) < 0
  · apply fromFlight (rev := true) (x := fun s => x (-s)) (v := fun s => -v (-s))
    · rw [abs_of_neg neg]
      exact (arc_iff (neg_nonneg.mpr neg.le)).mp arc.reverse
    · simp [sign,abs_of_neg neg]
  · apply fromFlight (rev := false) (x := x) (v := v)
    · rw [abs_of_nonneg (le_of_not_gt neg)]
      exact (arc_iff (le_of_not_gt neg)).mp arc
    · simp [sign,abs_of_nonneg (le_of_not_gt neg)]

end Track
end ThreeBody.EndpointDiscovery
