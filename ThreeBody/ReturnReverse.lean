module

public import ThreeBody.ReturnAccumulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. The opposite signed series undoes the exact mesh step
on a neighborhood, including independent reciprocal variations. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Filter Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x y : M} {g : Slide → Z}

structure Mesh (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ) : Prop where
  safe : Cell.Safe p h (2^k+1)
  inside : ∀ y : M, ‖y.val‖ ≤ 2^k/2
  regular : ∀ y : M, Regular y.val
  step : ∀ y : M, realStep p h y.val = (S y).val

theorem opposite {R : ℝ} (safe : Cell.Safe p h R) : Cell.Safe p (-h) R := by
  simpa [Cell.Safe] using safe

theorem undo (safe : Cell.Safe p h (2^k+1)) {z : Z} (small : ‖z‖ ≤ 2^k) :
    realStep p (-h) (realStep p h z) = z := by
  obtain ⟨w,start,stop,dw⟩ := step_arc safe (add_le_add_left small 1)
  apply step_eq (opposite safe)
  · rw [← stop]
    exact (dw 1 (by simp)).1
  refine ⟨fun t => w (1-t),by simpa using stop,by simpa using start,?_⟩
  intro t ht
  have d := dw (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨d.1,?_⟩
  simpa [Function.comp_def] using d.2.scomp t ((hasDerivAt_id' t).const_sub 1)

structure Disk (y : M) (g : Slide → Z) : Prop where
  center : g 0 = y.val
  hol : AnalyticAt ℝ g 0
  graph : ∀ᶠ u in 𝓝 0, liftState (g u) = g u

namespace Mesh
variable (m : Mesh p h S k)
include m

theorem small (y : M) : ‖y.val‖ < 2^k := by
  linarith [m.inside y,show (0:ℝ) < 2^k by positivity]

theorem back (y : M) : realStep p (-h) (S y).val = y.val := by
  rw [← m.step,undo m.safe (m.small y).le]

theorem along (j : ℕ) (y : M) : (realStep p h)^[j] y.val = (S^[j] y).val := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,m.step,Function.iterate_succ_apply']

theorem cont : Continuous S := by
  apply continuous_induced_rng.mpr
  rw [show Subtype.val ∘ S = realStep p h ∘ Subtype.val from funext fun y => (m.step y).symm]
  exact continuous_iff_continuousAt.mpr fun y =>
    (analyticStep m.safe (m.small y).le).continuousAt.comp continuous_subtype_val.continuousAt

theorem hol (i : ℕ) (y : M) : AnalyticAt ℝ ((realStep p h)^[i]) y.val := by
  induction i generalizing y with
  | zero => exact analyticAt_id
  | succ i ih =>
    rw [Function.iterate_succ]
    apply AnalyticAt.comp _ (analyticStep m.safe (m.small y).le)
    rw [m.step]
    exact ih _

theorem retract (y : M) :
    ∀ᶠ z in 𝓝 y.val, realStep p (-h) (realStep p h z) = z :=
  (continuousAt_id.norm.eventually (gt_mem_nhds (m.small y))).mono
    fun _ hz => undo m.safe (le_of_lt hz)

theorem pull (y : M) (a : Disk (S y) g) :
    Disk y (realStep p (-h) ∘ g) ∧
    realStep p h ∘ (realStep p (-h) ∘ g) =ᶠ[𝓝 0] g := by
  have safe := opposite m.safe
  have hol : AnalyticAt ℝ (realStep p (-h)) (g 0) := by
    rw [a.center]; exact analyticStep safe (m.small _).le
  have bd : ‖g 0‖ < 2^k := by rw [a.center]; exact m.small _
  have reg : Regular (g 0) := by rw [a.center]; exact m.regular _
  have near := a.hol.continuousAt.norm.eventually (gt_mem_nhds bd)
  refine ⟨⟨by rw [Function.comp_apply,a.center,m.back],hol.comp a.hol,?_⟩,?_⟩
  · filter_upwards [near,a.graph,a.hol.continuousAt.eventually reg.near] with u hu fix r
    obtain ⟨w,start,stop,dw⟩ := step_arc safe (add_le_add_left (le_of_lt hu) 1)
    rw [Function.comp_apply,← stop]
    exact (path_graph (m := p) (h := -h) r (start.trans fix.symm) dw (by simp : (1:ℝ) ∈ Icc 0 1)).1
  · filter_upwards [near] with u hu
    simpa using undo safe (le_of_lt hu)

end Mesh
end ThreeBody.ReturnRows
