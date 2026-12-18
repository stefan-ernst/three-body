module

public import ThreeBody.ReturnReverse
public import ThreeBody.PredictionCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-98. Center and spin identities on an arbitrary compact
regular mesh with dense forward visits. The free center velocity
vanishes by boundedness. Masses need not have a special ratio. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Filter Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {z : Z}

def total (p : Body → ℚ) (b : Bool) : Z →L[ℝ] V3 := LinearMap.toContinuousLinearMap {
  toFun := fun z => weighted (fun i => (p i:ℝ)) (if b then vel z else pos z)
  map_add' := by
    intro z w; funext i
    cases b <;> simp [weighted,pos,vel,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c z; funext i
    cases b <;> simp [weighted,pos,vel,Finset.mul_sum,mul_left_comm c] }

theorem drift_mass (p : Body → ℚ) (u : Slide) (z : Z) :
    massForm p (driftL u) z = dot (originPart u) (total p true z) := by
  change omega p (driftL u) z = _
  simp [omega,LaunchVariation.pair,dot,pos,vel,driftL,total,weighted,Fin.sum_univ_three]
  ring

theorem drift_moment (zero : total p true z = 0) (u : Slide) :
    moment p (z + driftL u) = moment p z := by
  have e (j) := congrFun zero j
  simp [total,weighted,vel,Fin.sum_univ_three] at e
  funext i
  fin_cases i <;> simp [moment,angular,weighted,cross,driftL,pos,vel,Fin.sum_univ_three]
  · linear_combination (originPart u 1) * e 2 - (originPart u 2) * e 1
  · linear_combination (originPart u 2) * e 0 - (originPart u 0) * e 2
  · linear_combination (originPart u 0) * e 1 - (originPart u 1) * e 0

theorem drift_graph (fix : liftState z = z) (u : Slide) :
    liftState (z + driftL u) = z + driftL u := by
  funext i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e)
  · rfl
  · rfl
  · simpa [liftState,graph,separation,pos,driftL] using congrFun fix (.inr e)

theorem drift_step (safe : Cell.Safe p h (2^k+1)) (u : Slide)
    (small : ‖z‖ ≤ 2^k) (room : ‖z + driftL u‖ ≤ 2^k) :
    realStep p h (z + driftL u) = realStep p h z + driftL u := by
  let f := fun w : Z => (h:ℝ) • field (fun i => (p i:ℝ)) w
  have shift (w) : f (w + driftL u) = f w := by
    unfold f
    congr 1
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [field,pos,vel,driftL]
  obtain ⟨a,start,stop,da⟩ := step_arc safe (add_le_add_left small 1)
  obtain ⟨b,init,last,db⟩ := step_arc safe (add_le_add_left room 1)
  rw [← stop,← last]
  refine unique_cell (f := f) (smooth_field _ _) zero_le_one (z := b)
    (w := fun t => a t + driftL u) (fun t ht => (db t ht).2) ?_ (by rw [init,start])
  intro t ht
  rw [shift]
  exact (da t ht).2.add_const _

private theorem still {g : ℝ → V3} (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g 0 t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : g t = g 0 := by
  have b := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ hs)
        (d s hs).differentiableAt,(d s hs).hasFDerivAt.fderiv]
      simp) ht (left_mem_Icc.mpr zero_le_one)
  exact b

private theorem center_arc {R : ℝ} {w : Z} (arc : Cell.Arc p h R z w) :
    total p true w = total p true z ∧
    total p false w = total p false z + (h:ℝ) • total p true z := by
  obtain ⟨a,rfl,rfl,d⟩ := arc
  have velEq (t) (ht : t ∈ Icc (0:ℝ) 1) : total p true (a t) = total p true (a 0) := by
    refine still (g := total p true ∘ a) (fun s hs => ?_) ht
    apply ((total p true).hasFDerivAt.comp_hasDerivAt s (d s hs).2).congr_deriv
    rw [map_smul]
    suffices total p true (field (fun i => (p i:ℝ)) (a s)) = 0 by rw [this,smul_zero]
    funext i
    simp [total,weighted,vel,field,edgeId,Fin.sum_univ_three]
    ring
  refine ⟨velEq 1 (by simp),?_⟩
  let v := (h:ℝ) • total p true (a 0)
  have drift (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (fun t => total p false (a t) - t • v) 0 s := by
    have dp : HasDerivAt (total p false ∘ a) v s := by
      apply ((total p false).hasFDerivAt.comp_hasDerivAt s (d s hs).2).congr_deriv
      rw [map_smul,show total p false (field (fun i => (p i:ℝ)) (a s)) =
        total p true (a s) from rfl,velEq s hs]
    simpa [Function.comp_def] using! dp.sub ((hasDerivAt_id' s).smul_const v)
  have eq := still drift (by simp : (1:ℝ) ∈ Icc 0 1)
  simpa [v,sub_eq_iff_eq_add] using eq

structure Balanced (p : Body → ℚ) (x : M) : Prop where
  fixed : ∀ y : M, liftState y.val = y.val
  spin : ∀ y : M, moment p y.val = moment p x.val
  speed : ∀ y : M, total p true y.val = 0
  center : ∀ y : M, total p false y.val = total p false x.val

theorem Mesh.balanced [CompactSpace M] (m : Mesh p h S k) (hn : h ≠ 0)
    (dense : DenseRange (fun i : ℕ => S^[i] x)) (fix : liftState x.val = x.val) :
    Balanced p x := by
  have arc (y : M) : Cell.Arc p h (2^k+1) y.val (S y).val := by
    rw [← m.step]
    exact step_arc m.safe (add_le_add_left (m.small y).le 1)
  have invariant {E : Type} [TopologicalSpace E] [T2Space E] (f : M → E) (c : Continuous f)
      (same : ∀ y, f (S y) = f y) (y : M) : f y = f x := by
    apply dense.induction_on y (p := fun z => f z = f x) (isClosed_eq c continuous_const)
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',same,ih]
  have cv (b) := (total p b).continuous.comp (continuous_subtype_val (p := fun y => y ∈ M))
  have speed (y : M) : total p true y.val = total p true x.val :=
    invariant _ (cv true) (fun y => (center_arc (arc y)).1) y
  have zero : total p true x.val = 0 := by
    funext i
    let f (y : M) := total p false y.val i
    have cf : Continuous f := (continuous_apply i).comp (cv false)
    obtain ⟨a,_,low⟩ := isCompact_univ.exists_isMinOn ⟨x,trivial⟩ cf.continuousOn
    obtain ⟨b,_,high⟩ := isCompact_univ.exists_isMaxOn ⟨x,trivial⟩ cf.continuousOn
    have eq (y : M) : f (S y) = f y + (h:ℝ) * total p true x.val i := by
      unfold f; rw [(center_arc (arc y)).2,speed]; rfl
    have ne : (h:ℝ) ≠ 0 := by exact_mod_cast hn
    exact (mul_eq_zero.mp (show (h:ℝ) * total p true x.val i = 0 by
      linarith [eq a,eq b,show f a ≤ f (S a) from low trivial,
        show f (S b) ≤ f b from high trivial])).resolve_left ne
  refine ⟨?_,invariant _ ((moment_smooth p).continuous.comp continuous_subtype_val)
    (fun y => cell_moment (arc y)),fun y => (speed y).trans zero,
    invariant _ (cv false) (fun y => ?_)⟩
  · intro y
    have c : Continuous (fun z : M => liftState z.val) :=
      continuous_iff_continuousAt.mpr fun z =>
        (m.regular z).smooth.continuousAt.comp continuous_subtype_val.continuousAt
    apply dense.induction_on y (p := fun z => liftState z.val = z.val)
      (isClosed_eq c continuous_subtype_val)
    intro i
    induction i with
    | zero => exact fix
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a,start,stop,d⟩ := arc (S^[i] x)
      rw [← stop]
      exact (path_graph (m := p) (h := h) (m.regular _) (start.trans ih.symm) d
        (by simp : (1:ℝ) ∈ Icc 0 1)).1
  · simp only [(center_arc (arc y)).2,speed,zero,smul_zero,add_zero]

end ThreeBody.ReturnRows
