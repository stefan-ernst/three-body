module

public import ThreeBody.ReturnVisits

/-! TB-98. Pull the launch disk back from any future hit.
Changing the hit does not change the germ. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k N : ℕ}
  {x y : M} {g : Slide → Z} {a : M → Slide} {U : Set M}

theorem Mesh.rewind (m : Mesh p h S k) (y : M) (i : ℕ) :
    ∀ᶠ z in 𝓝 y.val, (realStep p (-h))^[i] ((realStep p h)^[i] z) = z := by
  induction i generalizing y with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ i ih =>
    have c := (analyticStep m.safe (m.small y).le).continuousAt.tendsto
    rw [m.step] at c
    filter_upwards [c.eventually (ih (S y)),m.retract y] with z hz e
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply,hz,e]

namespace Window
variable (w : Window p h S x U N g a) (m : Mesh p h S k)

def pullback (p : Body → ℚ) (h : ℚ) (S : M → M) (g : Slide → Z) (a : M → Slide)
    (y : M) (i : ℕ) := (realStep p (-h))^[i] ∘ atOffset g a (S^[i] y)

theorem succ (i : ℕ) : pullback p h S g a y (i+1) =
    realStep p (-h) ∘ pullback p h S g a (S y) i := by
  simp only [pullback,Function.iterate_succ_apply S,Function.iterate_succ',Function.comp_assoc]

include w

theorem disk (hy : y ∈ U) : Disk y (atOffset g a y) := by
  have c : Tendsto (fun u => a y + u) (𝓝 0) (𝓝 (a y)) := by
    simpa using (show Continuous (fun u => a y + u) by fun_prop).tendsto 0
  refine ⟨by simp [atOffset,w.value y hy],?_,c.eventually (w.graph y hy)⟩
  apply AnalyticAt.comp (f := fun u => a y + u) _ (analyticAt_const.add analyticAt_id)
  simpa using w.hol y hy

include m

theorem pulled (i : ℕ) (hy : S^[i] y ∈ U) : Disk y (pullback p h S g a y i) := by
  induction i generalizing y with
  | zero => exact w.disk hy
  | succ i ih =>
    rw [succ]
    exact (m.pull y (ih (y := S y) (by rwa [Function.iterate_succ_apply] at hy))).1

variable (dense : DenseRange (fun i : ℕ => S^[i] x))
include dense

private theorem later (i j : ℕ) (le : i ≤ j) (bd : j ≤ N+1)
    (hi : S^[i] y ∈ U) (hj : S^[j] y ∈ U) :
    pullback p h S g a y j =ᶠ[𝓝 0] pullback p h S g a y i := by
  have eq := w.bridge m dense (j-i) (by omega) hi
    (by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel le])
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel le] at eq
  have c := (w.disk hi).hol.continuousAt.tendsto
  rw [(w.disk hi).center] at c
  filter_upwards [eq,c.eventually (m.rewind _ (j-i))] with u e undo
  simp only [pullback,Function.comp_apply,← e]
  rw [show j = i+(j-i) by omega,Function.iterate_add_apply,Nat.add_sub_cancel_left,undo]

theorem agree (i j : ℕ) (bi : i ≤ N+1) (bj : j ≤ N+1)
    (hi : S^[i] y ∈ U) (hj : S^[j] y ∈ U) :
    pullback p h S g a y i =ᶠ[𝓝 0] pullback p h S g a y j := by
  rcases le_total i j with le|le
  · exact (w.later m dense i j le bj hi hj).symm
  · exact w.later m dense j i le bi hj hi

theorem pattern : ∃ G, Pattern p h S k G ∧ G x = g := by
  classical
  have hits (y : M) : ∃ i ≤ N, S^[i] y ∈ U ∧ (y = x → i = 0) := by
    by_cases e : y = x
    · exact ⟨0,Nat.zero_le _,by simpa [e] using w.start,fun _ => rfl⟩
    obtain ⟨i,b,h⟩ := w.reach y
    exact ⟨i,b,h,fun eq => (e eq).elim⟩
  choose i b hit using hits
  let G (y : M) := pullback p h S g a y (i y)
  have d (y : M) : Disk y (G y) := w.pulled m _ (hit y).1
  have changeHit (y : M) (j : ℕ) (bj : j ≤ N+1) (hj : S^[j] y ∈ U) :
      G y =ᶠ[𝓝 0] pullback p h S g a y j :=
    w.agree m dense _ _ (Nat.le_succ_of_le (b y)) bj (hit y).1 hj
  refine ⟨G,⟨fun y => (d y).center,m.inside,m.regular,fun y => (d y).hol,
    fun y => (d y).graph,?_,?_⟩,?_⟩
  · intro y V hv
    have c := (m.cont.iterate (i y)).continuousAt (x := y)
    have small := ((w.offset _ (hit y).1).comp c).sub
      (continuousAt_const (y := a (S^[i y] y)))
    have move : Tendsto (fun z => a (S^[i y] z) - a (S^[i y] y)) (𝓝 y) (𝓝 0) := by
      simpa [Function.comp_def] using! small.tendsto
    filter_upwards [c.eventually (w.opened.mem_nhds (hit y).1),move.eventually hv] with z hz mem
    refine ⟨_,mem,?_⟩
    filter_upwards [changeHit z (i y) (Nat.le_succ_of_le (b y)) hz] with u hu
    rw [hu]
    simp only [G,pullback,Function.comp_apply,atOffset,← add_assoc,add_sub_cancel]
  · intro y
    have eq := changeHit y (i (S y)+1) (Nat.succ_le_succ (b _))
      (by rw [Function.iterate_succ_apply]; exact (hit _).1)
    rw [succ] at eq
    filter_upwards [(d y).graph,eq,(m.pull y (d (S y))).2] with u fix e back
    rw [Function.comp_apply,graphStep,Function.comp_apply,fix,e]
    exact back
  · funext u
    simp [G,pullback,(hit x).2 rfl,atOffset,w.zero]

end Window
end ThreeBody.ReturnRows
