module

public import ThreeBody.LaunchRows
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-63 / R16a. Finite translation fibers, the linear transport estimate
before Fourier division, and error bounds for damping and local charts.
All time derivatives are real, including on complexified fibers viewed
as real normed spaces. -/
@[expose] public section
noncomputable section
namespace ThreeBody.TorusBlocks
open Set hiding range

section Fibers
variable {P X : Type*} [AddCommGroup P] [TopologicalSpace P] [ContinuousAdd P]
  [TopologicalSpace X] [T2Space X] {K : P → X}

/-- Uniqueness along the continuous frequency line propagates every
coincidence to a translation symmetry. No density of cell times. -/
theorem fiber_iff {ι : Type*} {line : ι → P} (dense : DenseRange line)
    (cont : Continuous K)
    (flow : ∀ a b, K a = K b → ∀ t, K (a + line t) = K (b + line t))
    (a b : P) : K a = K b ↔ ∀ x, K (x + (b - a)) = K x := by
  constructor
  · intro eq x
    have same : (fun y => K (a + y)) = (fun y => K (b + y)) :=
      dense.equalizer (cont.comp (continuous_const.add continuous_id))
        (cont.comp (continuous_const.add continuous_id)) (funext (flow a b eq))
    have h := congrFun same (x - a)
    rwa [show a + (x - a) = x by abel, show b + (x - a) = x + (b - a) by abel,
      eq_comm] at h
  · intro per
    simpa [show a + (b - a) = b by abel] using (per a).symm

omit [AddCommGroup P] [ContinuousAdd P] in
/-- Local injectivity, as supplied by the immersion charts, makes each
compact fiber finite. At zero this bounds the translation stabilizer. -/
theorem finite_fiber [CompactSpace P] (cont : Continuous K)
    (charts : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn K U) (a : P) :
    (K ⁻¹' {K a}).Finite := by
  apply (isClosed_singleton.preimage cont).isCompact.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro x hx
  obtain ⟨U,ho,hu,hi⟩ := charts x
  refine ⟨U,ho,?_⟩
  ext y
  exact ⟨fun hy => hi hy.1 hu ((show K y = K a from hy.2).trans
    (show K x = K a from hx).symm), fun h => (show y = x from h).symm ▸ ⟨hu,hx⟩⟩

end Fibers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Module LinearMap in
/-- The Poisson count kills the residual quotient. `H = Ω⁻¹ Gᵀ` is
specified by its image; `I` is the tangent inside the constraint kernel.
No independence of the constraint rows is needed. -/
theorem no_residual [FiniteDimensional ℝ E]
    (Ω : LinearMap.BilinForm ℝ E) (nd : Ω.Nondegenerate) (refl : Ω.IsRefl)
    (G : E →ₗ[ℝ] F) (H : F →ₗ[ℝ] E) (normal : range H = Ω.orthogonal (ker G))
    (I : Submodule ℝ (ker G)) (iso : I ≤ (Ω.restrict (ker G)).orthogonal I)
    (rank : 2 * finrank ℝ I + finrank ℝ (range (G.comp H)) = finrank ℝ E) :
    I = (Ω.restrict (ker G)).orthogonal I := by
  let B := Ω.restrict (ker G)
  have sym : B.IsRefl := fun x y => refl x y
  have rad : B.orthogonal ⊤ = (range H).comap (ker G).subtype := by
    rw [normal]
    ext x
    change (∀ y : ker G, y ∈ (⊤ : Submodule ℝ (ker G)) → Ω y x = 0) ↔
      ∀ y ∈ ker G, Ω y x = 0
    exact ⟨fun h y hy => h ⟨y,hy⟩ trivial, fun h y _ => h y y.property⟩
  have size : finrank ℝ (B.orthogonal ⊤) =
      finrank ℝ (ker (G.comp (range H).subtype)) := by
    rw [← Submodule.finrank_map_subtype_eq (ker G) (B.orthogonal ⊤),
      ← Submodule.finrank_map_subtype_eq (range H) (ker (G.comp (range H).subtype)),
      rad, ker_comp, Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_comm]
  have count := LaunchRows.capacity G H (by
    rw [normal, BilinForm.finrank_orthogonal nd]
    have := G.finrank_range_add_finrank_ker
    omega)
  have dim := BilinForm.finrank_add_finrank_orthogonal sym I
  have le : finrank ℝ (I ⊓ B.orthogonal ⊤ : Submodule ℝ (ker G)) ≤
      finrank ℝ (B.orthogonal ⊤) := Submodule.finrank_mono inf_le_right
  apply Submodule.eq_of_le_of_finrank_le iso
  change finrank ℝ (B.orthogonal I) ≤ finrank ℝ I
  omega

/-- `R = LᵀΩ` on the constrained equation. The stack bound need only
hold on the constrained solution, not on escaping normal directions.
The resulting bound is affine in the duration. -/
theorem shear {A : ℝ → E →L[ℝ] E} {L : ℝ → F →L[ℝ] E}
    {C R C' : ℝ → E →L[ℝ] F} {u : ℝ → E} {M T : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M) (inv : ∀ t x, C t (L t x) = x)
    (du : ∀ t, HasDerivAt u (A t (u t)) t)
    (dl : ∀ t, HasDerivAt L ((A t).comp (L t)) t)
    (dc : ∀ t, HasDerivAt C (C' t) t)
    (dr : ∀ t, HasDerivAt R (-((R t).comp (A t))) t)
    (stack : ∀ t ∈ Icc 0 T, ‖u t - L t (C t (u t))‖ ≤ M * ‖R t (u t)‖)
    (coupling : ∀ t ∈ Ico 0 T, ‖C' t + (C t).comp (A t)‖ ≤ M) :
    ‖u T‖ ≤ M * ‖R 0 (u 0)‖ +
      ‖L T‖ * (‖C 0 (u 0)‖ + T * (M * (M * ‖R 0 (u 0)‖))) := by
  have row (t : ℝ) : HasDerivAt (fun s => R s (u s)) 0 t := by
    simpa using (dr t).clm_apply (du t)
  have transverse (t : ℝ) (h : t ∈ Icc 0 T) :
      ‖u t - L t (C t (u t))‖ ≤ M * ‖R 0 (u 0)‖ := by
    have diff := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun s => R s (u s)) (a := 0) (b := T) (C := 0)
      (fun s _ => (row s).continuousAt.continuousWithinAt)
      (fun s _ => (row s).hasDerivWithinAt) (fun _ _ => le_of_eq (norm_zero)) t h
    rw [zero_mul] at diff
    have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm diff (norm_nonneg _)))
    exact (stack t h).trans (by rw [eq])
  have phase (t : ℝ) : HasDerivAt (fun s => C s (u s))
      ((C' t + (C t).comp (A t)) (u t - L t (C t (u t)))) t := by
    simpa using LaunchRows.phase (A := A t) (b := 0) (R := 0) (e := u)
      inv (dc t) (by simpa using dl t) (by simpa using du t)
  have last := right_mem_Icc.mpr ht
  have diff := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun t => C t (u t)) (a := 0) (b := T)
    (fun t _ => (phase t).continuousAt.continuousWithinAt)
    (fun t _ => (phase t).hasDerivWithinAt)
    (fun t h => ((C' t + (C t).comp (A t)).le_of_opNorm_le (coupling t h) _).trans
      (mul_le_mul_of_nonneg_left (transverse t (Ico_subset_Icc_self h)) hm)) T last
  rw [sub_zero] at diff
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (transverse T last)
    (((L T).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
  linarith [norm_le_norm_sub_add (C T (u T)) (C 0 (u 0))]

/-- Pull a forced solution to the final time. Only the transported
forcing and initial vector need bounds; the rest of the operator can
grow arbitrarily. Use an affine majorant for higher jets. -/
theorem forced {T : ℝ} {u b : ℝ → E} {A K : ℝ → E →L[ℝ] E}
    {B B' : ℝ → ℝ} (ht : 0 ≤ T) (last : K T = 1)
    (du : ∀ t, HasDerivAt u (A t (u t) + b t) t)
    (dk : ∀ t, HasDerivAt K (-((K t).comp (A t))) t)
    (init : ‖K 0 (u 0)‖ ≤ B 0) (db : ∀ t, HasDerivAt B (B' t) t)
    (bound : ∀ t ∈ Ico 0 T, ‖K t (b t)‖ ≤ B' t) : ‖u T‖ ≤ B T := by
  have d (t : ℝ) : HasDerivAt (fun s => K s (u s)) (K t (b t)) t := by
    convert (dk t).clm_apply (du t) using 1
    simp [map_add]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => K t (u t)) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) init db bound (right_mem_Icc.mpr ht)
  simpa [last] using h

open Real in
/-- Damping transfers the constrained bound `J` without an extra factor
of duration. `D` bounds the coupling times the initial normal error. -/
theorem damped {T J D : ℝ} {u b : ℝ → E} {A K : ℝ → E →L[ℝ] E}
    (ht : 0 ≤ T) (hj : 0 ≤ J) (hd : 0 ≤ D) (last : K T = 1)
    (du : ∀ t, HasDerivAt u (A t (u t) + b t) t)
    (dk : ∀ t, HasDerivAt K (-((K t).comp (A t))) t)
    (init : ‖K 0 (u 0)‖ ≤ J * ‖u 0‖)
    (bound : ∀ t ∈ Ico 0 T, ‖K t (b t)‖ ≤ J * ‖b t‖)
    (decay : ∀ t ∈ Ico 0 T, ‖b t‖ ≤ D * exp (-t)) :
    ‖u T‖ ≤ J * (‖u 0‖ + D) := by
  let B := fun t => J * (‖u 0‖ + D * (1 - exp (-t)))
  have db (t : ℝ) : HasDerivAt B (J * (D * exp (-t))) t := by
    simpa [B] using ((((((hasDerivAt_id' t).neg.exp).const_sub 1).const_mul D).const_add
      ‖u 0‖).const_mul J)
  refine (forced ht last du dk (B := B) (by simpa [B] using init) db
    (fun t h => (bound t h).trans (mul_le_mul_of_nonneg_left (decay t h) hj))).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_right hd (sub_le_self _ (exp_pos _).le))) hj

section Damping
open Real
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reciprocal constraint is a cofactor identity for the polynomial
field, even away from the graph. `v` includes the chosen time sign. -/
theorem graph_row {r : ℝ → V} {w : ℝ → ℝ} {v : V} {t : ℝ}
    (dr : HasDerivAt r v t) (dw : HasDerivAt w (-(w t)^3 * ⟪r t,v⟫) t) :
    HasDerivAt (fun s => w s ^ 2 * ‖r s‖^2 - 1)
      (-2 * w t ^ 2 * ⟪r t,v⟫ * (w t ^ 2 * ‖r t‖^2 - 1)) t := by
  convert ((dw.pow 2).mul dr.norm_sq).sub_const 1 using 1
  norm_num
  ring

private theorem decay {w v : ℝ → V} {T : ℝ} (ht : 0 ≤ T)
    (dw : ∀ t, HasDerivAt w (v t) t)
    (diss : ∀ t ∈ Ico 0 T, ⟪w t, v t⟫ ≤ -‖w t‖^2) :
    ‖w T‖ ≤ exp (-T) * ‖w 0‖ := by
  let z := fun t => exp (2*t) * ‖w t‖^2
  have dz (t : ℝ) := (((hasDerivAt_id' t).const_mul 2).exp).mul (dw t).norm_sq
  have anti : AntitoneOn z (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t _ => (dz t).continuousAt.continuousWithinAt
    · exact fun t _ => (dz t).differentiableAt.differentiableWithinAt
    intro t h
    rw [interior_Icc] at h
    apply (dz t).deriv.trans_le
    linarith [mul_le_mul_of_nonneg_left (diss t ⟨h.1.le,h.2⟩) (exp_pos (2*t)).le]
  have h := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [z, mul_zero, exp_zero, one_mul] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_neg, exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact h

/-- Transfer the forward bound from `ker Q` to the full lifted equation.
`N = Q′ + QB` vanishes on the invariant kernel and is dissipative
on the range. `Q` need not be orthogonal at complex phases. -/
theorem lift_bound {Q Q' B K : ℝ → V →L[ℝ] V} {y : ℝ → V} {T J D : ℝ}
    (ht : 0 ≤ T) (hj : 0 ≤ J) (hd : 0 ≤ D)
    (proj : ∀ t x, Q t (Q t x) = Q t x)
    (dq : ∀ t, HasDerivAt Q (Q' t) t)
    (dy : ∀ t, HasDerivAt y (B t (y t)) t)
    (last : K T = 1) (dk : ∀ t, HasDerivAt K (-((K t).comp (B t))) t)
    (kernel : ∀ t ∈ Icc 0 T, ∀ x, Q t x = 0 → ‖K t x‖ ≤ J * ‖x‖)
    (inv : ∀ t x, Q t x = 0 → (Q' t + (Q t).comp (B t)) x = 0)
    (diss : ∀ t ∈ Ico 0 T, ∀ x, Q t x = x →
      ⟪x, (Q' t + (Q t).comp (B t)) x⟫ ≤ -‖x‖^2)
    (coupling : ∀ t ∈ Ico 0 T, ‖B t - (Q' t + (Q t).comp (B t))‖ ≤ D) :
    ‖y T‖ ≤ J * (‖y 0 - Q 0 (y 0)‖ + D * ‖Q 0 (y 0)‖) +
      exp (-T) * ‖Q 0 (y 0)‖ := by
  let N := fun t => Q' t + (Q t).comp (B t)
  let w := fun t => Q t (y t)
  let u := fun t => y t - w t
  let b := fun t => (B t - N t) (w t)
  have zero (t : ℝ) : Q t (u t) = 0 := by simp [u,w,proj]
  have dw (t : ℝ) : HasDerivAt w (N t (w t)) t := by
    have h : N t (y t - w t) = 0 := inv t _ (zero t)
    rw [map_sub, sub_eq_zero] at h
    rw [← h]
    exact (dq t).clm_apply (dy t)
  have du (t : ℝ) : HasDerivAt u (B t (u t) + b t) t := by
    convert (dy t).sub (dw t) using 1
    simp only [u,b,map_sub,sub_apply]
    abel
  have inside (t : ℝ) : Q t (b t) = 0 := by
    have h := (dq t).clm_apply (du t)
    simp only [zero] at h
    have eq := h.unique (hasDerivAt_const t (0 : V))
    rw [map_add, ← add_assoc] at eq
    change N t (u t) + Q t (b t) = 0 at eq
    simpa only [N,inv t _ (zero t),zero_add] using eq
  have small (t : ℝ) (h : t ∈ Icc 0 T) : ‖w t‖ ≤ exp (-t) * ‖w 0‖ :=
    decay h.1 dw (fun s hs => diss s (Ico_subset_Ico_right h.2 hs) _ (proj s (y s)))
  have estimate := damped ht hj (mul_nonneg hd (norm_nonneg (w 0))) last du dk
    (kernel 0 (left_mem_Icc.mpr ht) _ (zero 0))
    (fun t h => kernel t (Ico_subset_Icc_self h) _ (inside t)) (by
      intro t h
      refine ((B t - N t).le_of_opNorm_le (coupling t h) (w t)).trans ?_
      rw [mul_assoc, mul_comm ‖w 0‖]
      exact mul_le_mul_of_nonneg_left (small t (Ico_subset_Icc_self h)) hd)
  exact (norm_le_norm_sub_add (y T) (w T)).trans
    (add_le_add estimate (small T (right_mem_Icc.mpr ht)))

end Damping

/-- The Bernstein weights choose local polynomials evaluated at the
argument. Charge the full off-chart error against the bad weight. -/
theorem glue {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : ι → E) (y : E)
    (good : ι → Prop) [DecidablePred good] {δ B tail : ℝ}
    (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (hd : 0 ≤ δ) (hb : 0 ≤ B)
    (near : ∀ i, good i → ‖P i - y‖ ≤ δ) (far : ∀ i, ‖P i - y‖ ≤ B)
    (bad : (∑ i, if good i then 0 else w i) ≤ tail) :
    ‖(∑ i, w i • P i) - y‖ ≤ δ + tail * B := by
  have h : ‖∑ i, w i • (P i - y)‖ ≤
      ∑ i, (w i * δ + (if good i then 0 else w i) * B) := by
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nn i)]
    split
    · simpa using mul_le_mul_of_nonneg_left (near i ‹good i›) (nn i)
    · exact (mul_le_mul_of_nonneg_left (far i) (nn i)).trans
        (le_add_of_nonneg_left (mul_nonneg (nn i) hd))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass, one_mul] at h
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, one_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right bad hb))

end ThreeBody.TorusBlocks
