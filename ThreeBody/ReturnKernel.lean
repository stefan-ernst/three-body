module

public import ThreeBody.ReturnPaths
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Ring.Units

/-! TB-98. Extend a derivative bound from the actual forward orbit,
without assuming the existence of a continuous kernel projection. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnGroup
open Set Filter Module
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TopologicalSpace X]

omit [FiniteDimensional ℝ E] in
private theorem split (A : E →L[ℝ] F) : ∃ T : F →L[ℝ] E, ∀ v, A (T (A v)) = A v := by
  let f := A.toLinearMap
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨(s.comp p).toContinuousLinearMap,fun v => ?_⟩
  have a : p (f v) = f.rangeRestrict v := DFunLike.congr_fun hp (f.rangeRestrict v)
  change f (s (p (f v))) = f v
  rw [a]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict v))

/-- A section of the varying kernel through any specified vector.
Only continuity at the base point is needed. -/
theorem section_at (A : X → E →L[ℝ] F) (ha : Continuous A)
    (rank : ∀ y z, finrank ℝ (A y).range = finrank ℝ (A z).range)
    (x : X) (v : E) (hv : A x v = 0) :
    ∃ w : X → E, w x = v ∧ ContinuousAt w x ∧ ∀ᶠ y in 𝓝 x, A y (w y) = 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨T,hT⟩ := split (A x)
  let U (y : X) := (1 : E →L[ℝ] E) + T.comp (A y - A x)
  have hu : Continuous U := continuous_const.add (continuous_const.clm_comp (ha.sub continuous_const))
  have base : U x = 1 := by simp [U]
  have inv : ContinuousAt Ring.inverse (U x) := by
    rw [base]
    exact NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)
  refine ⟨fun y => Ring.inverse (U y) v, by simp [base],
    (inv.comp hu.continuousAt).clm_apply continuousAt_const,?_⟩
  have good : ∀ᶠ y in 𝓝 x, IsUnit (U y) :=
    hu.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [base]; exact isUnit_one))
  filter_upwards [good] with y hy
  have undo (u : E) : Ring.inverse (U y) (U y u) = u := by
    rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hy]
    rfl
  have inj : Function.Injective (U y).toLinearMap := Function.LeftInverse.injective
    (g := fun u => Ring.inverse (U y) u) undo
  have sub : (A y).ker.map (U y).toLinearMap ≤ (A x).ker := by
    rintro _ ⟨u,hu,rfl⟩
    change A y u = 0 at hu
    change A x (U y u) = 0
    simp [U,hu,hT]
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by
    rw [← (Submodule.equivMapOfInjective _ inj (A y).ker).finrank_eq]
    have ry := (A y).toLinearMap.finrank_range_add_finrank_ker
    have rx := (A x).toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ (A y).range + finrank ℝ (A y).ker = _ at ry
    rw [rank y x] at ry
    exact Nat.add_left_cancel (ry.trans rx.symm))
  have mem : v ∈ (A y).ker.map (U y).toLinearMap := eq.symm ▸ (show v ∈ (A x).ker from hv)
  obtain ⟨u,hu,rfl⟩ := mem
  change A y (Ring.inverse (U y) (U y u)) = 0
  rwa [undo]

theorem on_closure {ι : Type*} (z : ι → X) (dense : DenseRange z)
    (A : X → E →L[ℝ] F) (ha : Continuous A)
    (rank : ∀ y w, finrank ℝ (A y).range = finrank ℝ (A w).range)
    (P : X → E →L[ℝ] E) (hp : Continuous P) (B : ℝ)
    (along : ∀ i v, A (z i) v = 0 → ‖P (z i) v‖ ≤ B * ‖v‖)
    (x : X) (v : E) (hv : A x v = 0) : ‖P x v‖ ≤ B * ‖v‖ := by
  obtain ⟨w,hw,cont,ker⟩ := section_at A ha rank x v hv
  by_contra! bad
  have lt : ∀ᶠ y in 𝓝 x, B * ‖w y‖ < ‖P y (w y)‖ :=
    (continuousAt_const.mul cont.norm).eventually_lt
      (hp.continuousAt.clm_apply cont).norm (by simpa only [Pi.mul_apply,hw] using bad)
  obtain ⟨_,⟨i,rfl⟩,hi,err⟩ :=
    ((mem_closure_iff_frequently.mp (dense x)).and_eventually (ker.and lt)).exists
  exact err.not_ge (along i _ hi)

variable {M : Set E} [CompactSpace M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem propagated (z : ℝ → M) (V : E → E)
    (ode : ∀ t ≥ 0, HasDerivWithinAt (fun s => (z s).val) (V (z t)) (Ici 0) t)
    (g : E → F) (zero : g (z 0) = 0) (dg : ∀ a : M, DifferentiableAt ℝ g a)
    (U : M → F →L[ℝ] F) (cu : Continuous U)
    (law : ∀ a : M, fderiv ℝ g a (V a) = U a (g a)) :
    ∀ t ≥ 0, g (z t) = 0 := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn cu.continuousOn
  have deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun t => g (z t)) (U (z s) (g (z s))) (Ici 0) s := by
    rw [← law]
    exact (dg (z s)).hasFDerivAt.comp_hasDerivWithinAt s (ode s hs)
  intro t ht
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => g (z s)) (f' := fun s => U (z s) (g (z s))) (a := 0) (b := t) (K := K)
    (fun s hs => (deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) zero
    (fun s _ => ((U (z s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK _ trivial) (norm_nonneg _))) t ⟨ht,le_rfl⟩

/-- No constraint values or variation bounds off the forward launch
orbit are inputs. The rate compares coverage to the forward envelope
in the *same* metric. The result is topological. -/
theorem from_launch (φ : Flow ℝ M) (x : M) (h : ℝ) (hh : 0 < h)
    {L : ℝ} (paths : Paths M L) (hl : 1 ≤ L)
    (V : E → E) (ode : ∀ t ≥ 0, HasDerivWithinAt (fun s => (φ s x).val) (V (φ t x)) (Ici 0) t)
    (g : E → F) (zero : g x = 0) (dg : ∀ a : M, DifferentiableAt ℝ g a)
    (cg : Continuous (fun a : M => fderiv ℝ g a))
    (rank : ∀ a b : M, finrank ℝ (fderiv ℝ g a).range = finrank ℝ (fderiv ℝ g b).range)
    (U : M → F →L[ℝ] F) (cu : Continuous U)
    (law : ∀ a : M, fderiv ℝ g a (V a) = U a (g a))
    (f : ℕ → E → E) (agree : ∀ k (a : M), f k a = (φ (k*h) a).val)
    (df : ∀ k (a : M), DifferentiableAt ℝ (f k) a)
    (cf : ∀ k, Continuous (fun a : M => fderiv ℝ (f k) a))
    (N : ℕ) (B : ℕ → ℝ) (hb : ∀ n ≥ N, 1 ≤ B n)
    (along : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ i : ℕ, ∀ v : E,
      fderiv ℝ g (φ (i*h) x) v = 0 → ‖fderiv ℝ (f k) (φ (i*h) x) v‖ ≤ B n * ‖v‖)
    (visits : ∀ n ≥ N, ∀ y, ∃ i : ℕ, i ≤ 2^n ∧
      3*(B n*L)*(n+2:ℝ)^2 * dist (φ (i*h) x) y ≤ 1) :
    ∃ _g : AddCommGroup M, IsTopologicalAddGroup M ∧ x = 0 ∧
      ∃ v : ContinuousAddMonoidHom ℝ M, DenseRange (fun i : ℕ => v (i*h)) ∧
        (∀ t, v t = φ t x) ∧ ∀ t y, φ t y = v t + y := by
  have dense := dense_visits (fun i : ℕ => φ (i*h) x) N (fun n => B n * L)
    (fun n hn => one_le_mul_of_one_le_of_one_le (hb n hn) hl) visits
  refine constrained φ x h paths hl g ?_ dg f agree df N B hb ?_ visits
  · have hz := propagated (fun t => φ t x) V ode g (by simpa using zero) dg U cu law
    have cont : Continuous (fun a : M => g a) := continuous_iff_continuousAt.mpr
      fun a => (dg a).continuousAt.comp continuous_subtype_val.continuousAt
    intro a
    exact dense.induction_on a (p := fun b => g b = 0)
      (isClosed_eq cont continuous_const) (fun i => hz (i*h) (by positivity))
  · intro n hn k hk
    exact on_closure _ dense _ cg rank _ (cf k) _ (along n hn k hk)

end ThreeBody.ReturnGroup
