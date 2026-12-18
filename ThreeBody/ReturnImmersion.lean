module

public import ThreeBody.ReturnAccumulation

/-! TB-98. Check rank only at launch. The tangent kernel is closed
in the center and transported forward. At visited points symplecticity
and the exact lift exclude any new zero direction. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Pattern
open PredictionTarget BlockArc BlockLearn Filter Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G : M → Slide → Z} {x : M} (t : Pattern p h S k G)
include t

theorem continuous_tangent (v : Slide) :
    Continuous (fun y => fderiv ℝ (G y) 0 v) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have c : ContinuousAt (fun a => fderiv ℝ (G y) a v) 0 :=
    (t.hol y).fderiv.continuousAt.clm_apply continuousAt_const
  refine tendsto_def.mpr fun V hv => ?_
  filter_upwards [t.overlap y _ (c.eventually hv)] with z hz
  obtain ⟨a,ha,same⟩ := hz
  change fderiv ℝ (G z) 0 v ∈ V
  rw [same.fderiv_eq,fderiv_comp_add_left,add_zero]
  exact ha

theorem tangent (safe : Cell.Safe p h (2^k+1)) (y : M) (v : Slide) :
    fderiv ℝ (G (S y)) 0 v =
      fderiv ℝ (graphStep p h) (G y 0) (fderiv ℝ (G y) 0 v) := by
  have d := ((t.room y).diff safe).hasFDerivAt.comp 0
    (t.hol y).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (d.congr_of_eventuallyEq (t.move y).symm).fderiv v

theorem no_loss (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0) (hm : ∀ i, 0 < p i)
    (y : M) (v : Slide) (zero : fderiv ℝ (G (S y)) 0 v = 0) :
    fderiv ℝ (G y) 0 v = 0 := by
  have vertical : Vertical (fderiv ℝ (G y) 0 v) := by
    apply mass_radical hm
    intro u
    have eq := step_symplectic (t.room y) safe hn (fderiv ℝ (G y) 0 v) u
    change massForm p (fderiv ℝ (graphStep p h) (G y 0) (fderiv ℝ (G y) 0 v))
      (fderiv ℝ (graphStep p h) (G y 0) u) = massForm p (fderiv ℝ (G y) 0 v) u at eq
    rw [← t.tangent safe,zero,map_zero] at eq
    exact eq.symm
  have ne : ∀ e, G y 0 (.inr e) ≠ 0 := by rw [t.center]; exact t.clear y
  exact bias_vertical ne vertical (bias_tangent_germ (t.hol y) (t.graph y) ne v)

theorem immersion [CompactSpace M] (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0)
    (hm : ∀ i, 0 < p i) (dense : DenseRange (fun i : ℕ => S^[i] x))
    (rank : Function.Injective (fderiv ℝ (G x) 0)) (y : M) :
    Function.Injective (fderiv ℝ (G y) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v zero
  let K := {z | fderiv ℝ (G z) 0 v = 0}
  have closed : IsClosed K := isClosed_eq (t.continuous_tangent v) continuous_const
  have along : range (fun j : ℕ => S^[j] y) ⊆ K := by
    rintro _ ⟨j,rfl⟩
    change fderiv ℝ (G (S^[j] y)) 0 v = 0
    induction j with
    | zero => exact zero
    | succ j ih => rw [Function.iterate_succ_apply',t.tangent safe,ih,map_zero]
  obtain ⟨i,near⟩ := t.approaches safe dense y
  have visit : fderiv ℝ (G (S^[i] x)) 0 v = 0 := closure_minimal along closed near
  suffices fderiv ℝ (G x) 0 v = 0 from rank (this.trans (map_zero _).symm)
  clear near
  induction i with
  | zero => exact visit
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at visit
    exact ih (t.no_loss safe hn hm _ v visit)

end ThreeBody.ReturnRows.Pattern
