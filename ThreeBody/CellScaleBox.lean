module
public import ThreeBody.CellScaleNodes
public import ThreeBody.BoxTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-156. Existence and confinement precede the trial. Locate the
common setup for both signs, including its complex comparison maps. -/
@[expose] public section
namespace ThreeBody.BoxCheck.Build
open PredictionTarget PredictionTarget.CellScale BlockArc BlockLearn
open Spatial Spatial.Clip Set Metric

def window (b B : ℕ) : ℚ := 2^(B-b)
noncomputable def cap (b : ℕ) : ℝ := 2^b+1

variable {q : BoxCheck.Cell} {b : ℕ}

theorem ordinary (mass : 0 < q.μ) (ready : Prepared q.μ b q.B (embed q.corner))
    (z : Param) (hz : ‖z‖ ≤ 1) :
    let a := input q z
    let H : ℝ := window b q.B
    ∃ x v, Solves a.m (Icc (-H) H) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
      ∀ t ∈ Icc (-H) H, ‖physical (x t) (v t)‖ ≤ cap b ∧
        ∀ i j, i ≠ j → 1/cap b ≤ separation (x t i) (x t j) := by
  intro a H
  obtain ⟨d,_,k,hk,Q,_,_,⟨m,run⟩,_⟩ := ready
  have near : launchAt q z ∈ closedBall (embed q.corner) (1/2^q.B) := by
    rw [mem_closedBall_iff_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simp only [Pi.sub_apply,launchAt,embed,add_sub_cancel_left,norm_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 1/2^q.B)]
    exact mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm z i).trans hz)
  have positive : ∀ i, 0 < (masses q.μ i:ℝ) := by
    intro i; fin_cases i <;> simp [masses,mass]
  have hp : 0 < H := by unfold H window; positivity
  have reach (t : ℝ) (ht : t ∈ Icc (-H) H) :
      ∃ x v, Arc a x v t ∧ ‖graph (x t) (v t)‖ ≤ cap b := by
    let rev := decide (t < 0)
    obtain ⟨safe,all⟩ := run rev
    obtain ⟨reg,result,small⟩ := all _ near
    have nz : step d rev ≠ 0 := by cases h : rev <;> simp [step,direction]
    obtain ⟨x,v,sol,mesh,bd⟩ := result.bounded_orbit positive nz reg
    have init : graph (x 0) (v 0) = graph a.p a.v := by
      simpa only [Nat.cast_zero,zero_mul,samples,Function.iterate_zero_apply] using!
        mesh 0 (Nat.zero_le _)
    have sub : uIcc 0 t ⊆ {s : ℝ | s/(step d rev:ℝ) ∈ Icc (0:ℝ) (2^(d+(q.B-b)))} := by
      intro s hs
      have eq : (2:ℝ)^(d+(q.B-b)) = H*2^d := by simp [H,window,pow_add,mul_comm]
      by_cases neg : t < 0
      · rw [uIcc_of_ge neg.le] at hs
        simp only [mem_ofPred_eq,mem_Icc,rev,step,direction,decide_eq_true neg,ite_true,
          Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,
          div_div_eq_mul_div,div_neg_eq_neg_div,div_one,eq]
        rw [← neg_mul]
        exact ⟨mul_nonneg (by linarith [hs.2]) (by positivity),
          mul_le_mul_of_nonneg_right (by linarith [hs.1,ht.1]) (by positivity)⟩
      · rw [uIcc_of_le (le_of_not_gt neg)] at hs
        simp only [mem_ofPred_eq,mem_Icc,rev,step,direction,decide_eq_false neg,
          Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,
          div_div_eq_mul_div,div_one,eq]
        exact ⟨mul_nonneg hs.1 (by positivity),
          mul_le_mul_of_nonneg_right (hs.2.trans ht.2) (by positivity)⟩
    exact ⟨x,v,restrict_motion sol (congrArg BlockArc.pos init) (congrArg BlockArc.vel init) sub,
      (bd safe small t (sub right_mem_uIcc)).trans
        (add_le_add_left (pow_le_pow_right₀ (by norm_num) hk) 1)⟩
  have inc : Icc (-H) H ⊆ Clip.domain a := fun t ht => by
    obtain ⟨x,v,arc,_⟩ := reach t ht
    exact ⟨x,v,arc⟩
  obtain ⟨x,v,s,hx,hv⟩ := Clip.maximal (inc ⟨neg_nonpos.mpr hp.le,hp.le⟩)
  refine ⟨x,v,⟨s.positive,fun t h => s.apart t (inc h),fun t h => s.velocity t (inc h),
    fun t h => s.gravity t (inc h)⟩,hx,hv,?_⟩
  intro t ht
  obtain ⟨u,w,arc,bound⟩ := reach t ht
  obtain ⟨ex,ev⟩ := arc.unique (restrict_motion s hx hv (prefix_mem (inc ht))) right_mem_uIcc
  rw [ex,ev] at bound
  have hc : 0 < cap b := by unfold cap; positivity
  refine ⟨(pi_norm_le_iff_of_nonneg hc.le).mpr fun i =>
    (norm_le_pi_norm (graph (x t) (v t)) (.inl i)).trans bound,?_⟩
  intro i j ij
  have gap := s.apart t (inc ht) i j ij
  have inv := (norm_le_pi_norm (graph (x t) (v t)) (.inr (edgeId i j))).trans bound
  rw [reciprocal _ _ i j ij,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gap),← one_div,
    div_le_iff₀ gap,mul_comm] at inv
  exact (div_le_iff₀ hc).mpr inv

open BoxInterpolation in
def Common (q : BoxCheck.Cell) (b j : ℕ) :=
  let (c,s) := Search.decode j
  s = b+2 ∧ c.n = c.depth+(q.B-b) ∧ c.depth ≤ b ∧ c.box ≤ b ∧
  (∃ g : CLaunch → Chart.CZ, AnalyticOnNhd ℂ g (CellScale.domain q.B (embed q.corner)) ∧
    (∀ y ∈ closedBall (embed q.corner) (CellScale.width/2^q.B),
      g (Chart.embed y) = inputPoint c.box (reference q.μ (flatten.symm y))) ∧
    ∀ rev, Disk q.μ (step c.depth rev) c.box c.n g
      (CellScale.domain q.B (embed q.corner)) (2^b)) ∧
  (∀ rev, BlockLearn.Cell.Safe (masses q.μ) (step c.depth rev) (2^c.box+1) ∧
    ∀ y ∈ closedBall (embed q.corner) (1/2^q.B), Regular (reference q.μ (flatten.symm y)) ∧
      ∀ i ≤ 2^c.n, ‖samples (masses q.μ) (step c.depth rev) i
        (reference q.μ (flatten.symm y))‖ ≤ 2^c.box) ∧
  ∀ rev i, i ∈ grid (order q) →
    let u := nodeQuery q rev (order q) i
    (∀ l r, l ≠ r → 0 < u.square l r) ∧ Trained c u (order q)

theorem schedule (ready : Prepared q.μ b q.B (embed q.corner)) (hb : b ≤ q.B) :
    ∃ j < limit q, Common q b j := by
  obtain ⟨d,hd,k,hk,Q,_,disk,⟨_,run⟩,train⟩ := ready
  let L := order q
  let c := plan (d+(q.B-b)) d k Q L
  have all (rev i) (hi : i ∈ BoxInterpolation.grid L) :=
    train L _ (node_near q hi) rev q.p (by
      change (q.B + ((direction rev).num.natAbs.size + (direction rev).den.size + 1) +
        q.p + 1 + 4)^2 ≤ (q.B+q.p+16)^2
      apply Nat.pow_le_pow_left
      have bits : (direction rev).num.natAbs.size + (direction rev).den.size + 1 ≤ 4 := by
        cases rev <;> decide
      omega)
  obtain ⟨F,H,r,_⟩ := (all false 0 (by simp [BoxInterpolation.grid,Fintype.mem_piFinset])).2
  obtain ⟨hn,hu,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := Uniform.within r
  have le : b+2 ≤ L := (show b+2 ≤ q.B+q.p+16 by omega).trans (Nat.le_pow (by decide))
  have fit : b+2 ≤ Uniform.width 9 L := le.trans
    ((Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_add_right ..))
  refine ⟨Search.index c (b+2),Search.index_lt ⟨hn,hu,h₁,h₂,h₃,h₄,h₅,h₆,fit⟩,?_⟩
  rw [Common,Search.roundtrip]
  exact ⟨rfl,rfl,hd,hk,disk,fun rev => ⟨(run rev).1,fun y hy =>
    ⟨((run rev).2 y hy).1,((run rev).2 y hy).2.2⟩⟩,all⟩

end ThreeBody.BoxCheck.Build
