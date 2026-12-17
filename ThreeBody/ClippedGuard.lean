module
public import ThreeBody.ClippedClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A launch-only test. The same finite expression is evaluated at
independent, prescribed arguments; no state is passed between checks. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape.Power Set Filter Topology

structure Guard (a : Input) (c : Plan) (M : ℕ) (T : ℝ) : Prop where
  valid : c.Valid
  mass : ∑ i, a.m i ≤ c.H
  launch : LaunchBound a c.H
  start : ∀ i j, i ≠ j → 1/c.H < separation (a.p i) (a.p j) ∧ separation (a.p i) (a.p j) < c.H
  fine : c.rate ≤ 1/c.H
  mesh : 4*c.H^4 ≤ (M:ℝ)
  check : ∀ u < M, node M u ≤ T → ∀ i j, i ≠ j →
    let z := c.predict a (node M u) i j / U (node M u)
    3/c.H < z ∧ z+2/c.H < c.H

variable {a : Input} {c : Plan} {x v : Path 3} {T t H : ℝ} {M : ℕ}

theorem Flight.continuous (s : Flight a x v T) (ht : t ∈ Icc 0 T) (i j : Body) :
    ContinuousAt (fun u => gap x u i j) t := by
  have q : ContinuousAt x t := continuousAt_pi.mpr fun m =>
    continuousAt_pi.mpr fun k => (s.sol.velocity t ht m k).continuousAt
  have u : ContinuousAt U t := du.continuousAt
  have p : ContinuousAt (normed x) t := (u.inv₀ (Escape.Power.up ht.1).ne').smul q
  have coord (l k : Body) := continuousAt_pi.mp (continuousAt_pi.mp p l) k
  exact (tendsto_finsetSum Finset.univ fun k _ =>
    ((coord j k).tendsto.sub (coord i k).tendsto).pow 2).sqrt

namespace Guard
variable (g : Guard a c M T) (s : Flight a x v T)
include g s

theorem strict (ht : t ∈ Icc 0 T) (b : Inside a x t c.H) (i j : Body) (ij : i ≠ j) :
    1/c.H < gap x t i j ∧ gap x t i j < c.H := by
  have hp : 0 < c.H := by linarith [g.valid.large]
  have mp : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) g.mesh
  obtain ⟨u,hu,r,z⟩ := previous (by exact_mod_cast mp : 0 < M) ht.1
  have f := s.restrict ht.2
  have h := (clock_node hu).1
  have a := f.variation b g.launch h r ⟨ht.1,le_rfl⟩ i j
  have d : |gap x t i j-gap x (node M u) i j| ≤ 1/c.H := by
    apply a.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z
      (by positivity : 0 ≤ c.H^3)) (by norm_num : (0:ℝ) ≤ 4)).trans
    have m := g.mesh
    field_simp
    linarith
  have e := (f.normal_error g.valid b ⟨h,r⟩ i j).trans g.fine
  obtain ⟨lo,hi⟩ := g.check u hu (r.trans ht.2) i j ij
  simp only [div_eq_mul_inv] at lo hi d e ⊢
  constructor <;> linarith [abs_le.mp d,abs_le.mp e]

theorem sound : Inside a x T c.H := by
  let S := {u | ∀ i j, i ≠ j → 1/c.H ≤ gap x u i j ∧ gap x u i j ≤ c.H}
  have cl : IsClosed (S ∩ Icc 0 T) := by
    unfold S
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro i
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro j
    by_cases ij : i = j
    · simpa [ij] using (isClosed_Icc : IsClosed (Icc (0:ℝ) T))
    have cg : ContinuousOn (fun u => gap x u i j) (Icc 0 T) :=
      fun _ hu => (s.continuous hu i j).continuousWithinAt
    have lo := isClosed_Icc.isClosed_le (continuousOn_const (c:=1/c.H)) cg
    have hi := isClosed_Icc.isClosed_le cg (continuousOn_const (c:=c.H))
    convert lo.inter hi using 1
    ext t
    simp [ij,and_assoc,and_left_comm,and_comm]
  have start : 0 ∈ S := by
    intro i j ij
    obtain ⟨lo,hi⟩ := g.start i j ij
    simpa [gap,normed,U,s.pos] using And.intro lo.le hi.le
  have step (t : ℝ) (ht : t ∈ Ico 0 T) (past : Icc 0 t ⊆ S) : S ∈ 𝓝[>] t := by
    have b : Inside a x t c.H := fun _ hu =>
      ⟨g.valid.large,s.sol.positive,g.mass,past hu⟩
    have l : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    apply mem_nhdsWithin_of_mem_nhds
    change ∀ᶠ u in 𝓝 t, ∀ i j, i ≠ j → 1/c.H ≤ gap x u i j ∧ gap x u i j ≤ c.H
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ij : i = j
    · simp [ij]
    obtain ⟨lo,hi⟩ := g.strict s l b i j ij
    have q := (s.continuous l i j).tendsto
    exact ((q.eventually_const_lt lo).and (q.eventually_lt_const hi)).mono
      fun _ h _ => ⟨h.1.le,h.2.le⟩
  have all := cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset start step
  exact fun _ hu => ⟨g.valid.large,s.sol.positive,g.mass,all hu⟩

theorem query {q : Plan} (ok : q.Valid) (same : q.H = c.H)
    (ht : t ∈ Icc 0 T) (p : ℕ) (budget : 2*t*q.rate ≤ 1/2^p) (i j : Body) :
    2*|separation (x t i) (x t j)-q.predict a t i j| ≤ 1/2^p := by
  have b : Inside a x T q.H := same.symm ▸ g.sound s
  rw [mul_assoc] at budget
  exact (mul_le_mul_of_nonneg_left (s.truncation ok b ht i j) (by norm_num)).trans budget

end Guard
end ThreeBody.Spatial.Clip
