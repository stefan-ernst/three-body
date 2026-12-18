module

public import ThreeBody.ReturnCell
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-! TB-98. Recover the discrete hypotheses from a cofactor identity,
forward visits and restricted transport. No inverse, smooth extension
of a long step, or constraint propagation is assumed. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnCell
open BlockArc BlockLearn PredictionTarget ReturnGroup Set Filter Metric Module
open Chart (CZ)

variable {M : Set Z} {S : M → M} {p : Body → ℚ} {h : ℚ} {x : M} {k : ℕ}

private theorem onto [CompactSpace M] {L : ℝ} (paths : Paths M L) (cs : Continuous S)
    (dense : DenseRange (fun i : ℕ => S^[i] x)) : Function.Surjective S := by
  have closed := (isCompact_range cs).isClosed
  have cover (y : M) : y ∈ ({x} ∪ range S : Set M) := by
    apply dense.induction_on y (p := fun z => z ∈ ({x} ∪ range S : Set M))
      (isClosed_singleton.union closed)
    rintro (_|i)
    · exact Or.inl rfl
    · exact Or.inr ⟨S^[i] x,(Function.iterate_succ_apply' S i x).symm⟩
  intro y
  rcases cover y with eq|mem
  · obtain rfl : y = x := eq
    change y ∈ range S
    by_contra bad
    obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl y bad
    have far : ε ≤ dist (S y) y := not_lt.mp fun lt =>
      sub (mem_ball.mpr lt) (mem_range_self y)
    obtain ⟨γ,u,left,right,path⟩ := paths (S y) y
    have cont : ContinuousOn (fun t => (γ t).val) (Icc (0:ℝ) 1) :=
      fun t ht => (path t ht).1.continuousWithinAt
    have cd : ContinuousOn (fun t => dist (γ t) y) (Icc (0:ℝ) 1) :=
      by
        simp only [Subtype.dist_eq,dist_eq_norm]
        exact (cont.sub continuousOn_const).norm
    obtain ⟨t,_,hit⟩ := intermediate_value_Icc zero_le_one cd
      (show ε/2 ∈ Icc (dist (γ 0) y) (dist (γ 1) y) by
        rw [left,right,dist_self]; constructor <;> linarith)
    change dist (γ t) y = ε/2 at hit
    rcases cover (γ t) with same|mem
    · rw [show γ t = y from same,dist_self] at hit
      linarith
    · exact sub (mem_ball.mpr (by linarith : dist (γ t) y < ε)) mem
  · exact mem

private theorem smooth (safe : Cell.Safe p h (2^k+1))
    (step : ∀ y : M, realStep p h y = (S y).val) (cap : ∀ y : M, ‖y.val‖ ≤ 2^k)
    (j : ℕ) (y : M) : ContDiffAt ℝ 1 (samples p h j) y.val := by
  have along (i : ℕ) : (realStep p h)^[i] y.val = (S^[i] y).val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,step,Function.iterate_succ_apply']
  have hol : AnalyticAt ℂ ((complexStep p h)^[j]) (Chart.embed y.val) := by
    apply iterate_analytic safe
    intro i _
    rw [iterate_real,Chart.norm_embed,along]
    exact add_le_add_left (cap _) _
  have emb : ContDiff ℝ 1 (Chart.embed : Z → CZ) :=
    contDiff_pi.mpr fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ i)
  have comp := ((hol.restrictScalars (𝕜 := ℝ)).contDiffAt (n := 1)).comp y.val
    (f := Chart.embed) emb.contDiffAt
  refine contDiffAt_pi' fun i => ?_
  have real := Complex.reCLM.contDiff.contDiffAt.comp y.val (contDiffAt_pi.mp comp i)
  simpa [Function.comp_def,iterate_real,samples] using real

private theorem preserve {m : ℕ} {g : Z → Fin m → ℝ}
    (safe : Cell.Safe p h (2^k+1)) {y : Z} (cap : ‖y‖ ≤ 2^k) (zero : g y = 0)
    (dg : Differentiable ℝ g) (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field (fun i => (p i:ℝ)) z) = U z (g z)) :
    g (realStep p h y) = 0 := by
  obtain ⟨z,start,stop,sol⟩ := step_arc safe (add_le_add_left cap _)
  let V := fun w => (h:ℝ) • U w
  obtain ⟨C,bd⟩ := (isCompact_closedBall (0:Z) (2^k+1)).exists_bound_of_continuousOn
    (show Continuous V from cu.const_smul (h:ℝ)).continuousOn
  have deriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => g (z s)) (V (z t) (g (z t))) t := by
    have d := (dg (z t)).hasFDerivAt.comp_hasDerivAt t (sol t ht).2
    rw [map_smul,law] at d
    exact d
  rw [← stop]
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t => g (z t)) (f' := fun t => V (z t) (g (z t))) (a := 0) (b := 1) (K := C)
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by rwa [start]) (fun t ht => ((V (z t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bd _ (mem_closedBall_zero_iff.mpr
        (sol t (Ico_subset_Icc_self ht)).1)) (norm_nonneg _))) 1 (by simp)

structure Constrained (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) : Prop where
  step : ∀ y : M, realStep p h y = (S y).val
  estimates : ∃ (m : ℕ) (g : Z → Fin m → ℝ) (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (L : ℝ) (N : ℕ) (B : ℕ → ℝ),
    Paths M L ∧ 1 ≤ L ∧ g x = 0 ∧ ContDiff ℝ 1 g ∧ Continuous U ∧
    (∀ z : Z, fderiv ℝ g z (field (fun i => (p i:ℝ)) z) = U z (g z)) ∧
    (∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range) ∧
    (∀ n ≥ N, 1 ≤ B n) ∧
    (∀ n ≥ N, ∀ i ≤ 2^(n+1), ∀ j : ℕ, ∀ u : Z,
      fderiv ℝ g (S^[j] x) u = 0 →
      ‖fderiv ℝ (samples p h i) (S^[j] x) u‖ ≤ B n * ‖u‖) ∧
    ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, 3*(B n*L)*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1

theorem Constrained.returns [CompactSpace M] (a : Constrained p h S x)
    (safe : Cell.Safe p h (2^k+1)) (inside : ∀ y : M, ‖scaled k y‖ ≤ 1/2) :
    Returns p h S x := by
  obtain ⟨m,g,U,L,N,B,paths,hl,hx,dg,cu,law,rank,hb,bound,net⟩ := a.estimates
  have cap (y : M) : ‖y.val‖ ≤ 2^k := by
    have eq := congrArg norm (raw_input k y)
    rw [raw,norm_smul,norm_pow,Complex.norm_ofNat,inputPoint,Chart.norm_embed,Chart.norm_embed] at eq
    rw [← eq]
    exact mul_le_of_le_one_right (by positivity) ((inside y).trans (by norm_num))
  have sm := smooth safe a.step cap
  have cont : Continuous (fun y : M => (S y).val) := continuous_iff_continuousAt.mpr fun y => by
    simp_rw [← a.step]
    exact (sm 1 y).continuousAt.comp continuous_subtype_val.continuousAt
  have dense := dense_visits (fun i : ℕ => S^[i] x) N (fun n => B n * L)
    (fun n hn => one_le_mul_of_one_le_of_one_le (hb n hn) hl) net
  refine ⟨onto paths (cont.subtype_mk (fun y => (S y).property)) dense,a.step,
    m,g,L,N,B,paths,hl,hx,?_,fun _ => dg.differentiable (by norm_num) _,
    (dg.continuous_fderiv (by norm_num)).comp continuous_subtype_val,rank,
    fun i y => (sm i y).differentiableAt (by norm_num),?_,hb,bound,net⟩
  · intro y hy
    rw [← a.step]
    exact preserve safe (cap y) hy (dg.differentiable (by norm_num)) U cu law
  · intro i
    exact continuous_iff_continuousAt.mpr fun y =>
      ((sm i y).continuousAt_fderiv (by norm_num)).comp continuous_subtype_val.continuousAt

/-- The exponent-zero case needs only qualitative forward density.
No bound is imposed on other directions or on backward transport. -/
def BoundedKernel (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) : Prop :=
  DenseRange (fun i : ℕ => S^[i] x) ∧
  ∃ (m : ℕ) (g : Z → Fin m → ℝ) (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (L B : ℝ), Paths M L ∧ 1 ≤ L ∧ 1 ≤ B ∧ g x = 0 ∧ ContDiff ℝ 1 g ∧ Continuous U ∧
    (∀ z : Z, fderiv ℝ g z (field (fun i => (p i:ℝ)) z) = U z (g z)) ∧
    (∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range) ∧
    ∀ i j : ℕ, ∀ u : Z, fderiv ℝ g (S^[j] x) u = 0 →
      ‖fderiv ℝ (samples p h i) (S^[j] x) u‖ ≤ B * ‖u‖

theorem BoundedKernel.action [CompactSpace M] (a : BoundedKernel p h S x)
    (safe : Cell.Safe p h (2^k+1)) (step : ∀ y : M, realStep p h y = (S y).val)
    (cap : ∀ y : M, ‖y.val‖ ≤ 2^k) (cs : Continuous S)
    (along : ∀ i (y : M), samples p h i y = (S^[i] y).val) :
    Nonempty (Rotation S x) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : ℕ) (y z : M), dist (S^[i] y) (S^[i] z) ≤ C * dist y z := by
  obtain ⟨dense,m,g,U,L,B,paths,hl,hb,hx,dg,cu,law,rank,bound⟩ := a
  have zero (y : M) : g y = 0 := by
    apply dense.induction_on y (p := fun z => g z = 0)
      (isClosed_eq (dg.continuous.comp continuous_subtype_val) continuous_const)
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply',← step]
      exact preserve safe (cap _) ih (dg.differentiable (by norm_num)) U cu law
  have lip (i : ℕ) (y z : M) : dist (S^[i] y) (S^[i] z) ≤ B*L * dist y z := by
    have sm := smooth safe step cap i
    have cf : Continuous (fun w : M => fderiv ℝ (samples p h i) w) :=
      continuous_iff_continuousAt.mpr fun w =>
        ((sm w).continuousAt_fderiv (by norm_num)).comp continuous_subtype_val.continuousAt
    have cg := (dg.continuous_fderiv (by norm_num)).comp
      (continuous_subtype_val (p := fun w => w ∈ M))
    have est := restricted paths g zero (fun _ => dg.differentiable (by norm_num) _)
      (samples p h i) (fun w => (sm w).differentiableAt (by norm_num)) B (zero_le_one.trans hb)
      (on_closure _ dense _ cg rank _ cf _ (bound i)) y z
    rw [along,along] at est
    exact est
  refine ⟨of_modulus (onto paths cs dense) cs dense 0 (fun _ => B*L) ?_,B*L,
    zero_le_one.trans (one_le_mul_of_one_le_of_one_le hb hl),lip⟩
  exact fun _ _ i y z => (lip i y z).trans (le_add_of_nonneg_right (by positivity))

end ThreeBody.ReturnCell
