module

public import ThreeBody.EndpointChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-102. Intrinsic probes and completion of the physical endpoint
phase. No inverse of the two-form restricted to the leaf is used. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointConstraint
open Matrix Set EndpointChart

section Probes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affine_bound {f f' : ℝ → E} {h b : ℝ} {v : E} (hh : 0 < h)
    (df : ∀ t ∈ Icc 0 h, HasDerivAt f (f' t) t)
    (bend : ∀ t ∈ Icc 0 h, ‖f' t - v‖ ≤ b) :
    ‖f h - f 0 - h • v‖ ≤ b*h := by
  have bound := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - t • v) (f' := fun t => f' t - v)
    (fun t ht => by
      simpa using ((df t ht).fun_sub ((hasDerivAt_id' t).smul_const v)).hasDerivWithinAt)
    bend (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  simpa only [zero_smul, sub_zero, Real.norm_eq_abs, abs_of_pos hh, sub_right_comm] using bound

/-- A one-sided chord, also usable at a closed chart face. -/
theorem chord {f f' : ℝ → E} {h B : ℝ} (hh : 0 < h)
    (df : ∀ t ∈ Icc 0 h, HasDerivAt f (f' t) t)
    (bend : ∀ t ∈ Icc 0 h, ‖f' t - f' 0‖ ≤ B*h) :
    ‖f h - f 0 - h • f' 0‖ ≤ B*h*h :=
  affine_bound hh df bend

/-- Reset the derivative bound after composition, with noise already
charged on the two allowed endpoint fibres. -/
theorem reset {f f' : ℝ → E} {h B L δ M : ℝ} (hh : 0 < h)
    (df : ∀ t ∈ Icc 0 h, HasDerivAt f (f' t) t)
    (bend : ∀ t ∈ Icc 0 h, ‖f' t - f' 0‖ ≤ B*h)
    (gain : ‖f h - f 0‖ ≤ L*h + δ) (budget : L*h + δ + B*h*h ≤ M*h) :
    ‖f' 0‖ ≤ M := by
  have e := chord hh df bend
  have tri := norm_le_norm_sub_add (h • f' 0) (f h - f 0)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at tri
  exact le_of_mul_le_mul_left (by linarith : h * ‖f' 0‖ ≤ h * M) hh

/-- After each first-order reset, one scale controls both higher
derivatives. The two hypotheses are the chain-rule norm bounds for
the composite in coordinates at the actual middle point. -/
theorem double {A M b c : ℝ} (ha : 0 ≤ A) (hm : 1 ≤ M)
    (second : b ≤ A*M^2 + M*A)
    (third : c ≤ A^2*M^3 + 3*A*A*M + M*A^2) :
    b ≤ 3*M^2*A ∧ c ≤ (3*M^2*A)^2 := by
  have hn : 0 ≤ M := zero_le_one.trans hm
  have mono (i : ℕ) (hi : i ≤ 4) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hi) (sq_nonneg A)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show M ≤ M^2 by nlinarith) ha,
      mul_nonneg ha (sq_nonneg M)]
  · nlinarith [mono 1 (by decide), mono 3 (by decide),
      mul_nonneg (sq_nonneg A) (pow_nonneg hn 4)]

/-- A mixed second difference cancels all zeroth and first order
terms. `g` is the difference along the second coordinate and `v`
is the mixed derivative at the origin. -/
theorem mixed {g g' : ℝ → E} {h B ε : ℝ} {v a : E} (hh : 0 < h)
    (dg : ∀ t ∈ Icc 0 h, HasDerivAt g (g' t) t)
    (rate : ∀ t ∈ Icc 0 h, ‖g' t - h • v‖ ≤ 2*B*h*h)
    (samples : ‖a - (g h - g 0)‖ ≤ 4*ε) :
    ‖a - (h*h) • v‖ ≤ 4*ε + 2*B*h*h*h := by
  refine (norm_sub_le_norm_sub_add_norm_sub a (g h - g 0) _).trans (add_le_add samples ?_)
  simpa only [mul_smul] using affine_bound hh dg rate

/-- Unequal sides let the tangent displacement exceed the available
normal radius. `p` is the first partial and `w` the mixed partial. -/
theorem rectangle {f p w : ℝ → ℝ → E} {h k b ε : ℝ} {a : E} (hh : 0 < h) (hk : 0 < k)
    (df : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 k, HasDerivAt (fun s => f s u) (p t u) t)
    (dp : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 k, HasDerivAt (p t) (w t u) u)
    (bend : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 k, ‖w t u - w 0 0‖ ≤ b)
    (samples : ‖a - ((f h k - f h 0) - (f 0 k - f 0 0))‖ ≤ ε) :
    ‖a - (h*k) • w 0 0‖ ≤ ε + b*k*h := by
  let g (t : ℝ) := f t k - f t 0
  have dg (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt g (p t k - p t 0) t :=
    (df t ht k (right_mem_Icc.mpr hk.le)).fun_sub (df t ht 0 (left_mem_Icc.mpr hk.le))
  have rate (t : ℝ) (ht : t ∈ Icc 0 h) : ‖p t k - p t 0 - k • w 0 0‖ ≤ b*k :=
    affine_bound hk (dp t ht) (bend t ht)
  refine (norm_sub_le_norm_sub_add_norm_sub a (g h - g 0) _).trans (add_le_add samples ?_)
  simpa only [mul_smul] using affine_bound hh dg rate

/-- Square case, including repeated coordinate directions. -/
theorem corners {f p w : ℝ → ℝ → E} {h B ε : ℝ} {a : E} (hh : 0 < h)
    (df : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 h, HasDerivAt (fun s => f s u) (p t u) t)
    (dp : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 h, HasDerivAt (p t) (w t u) u)
    (bend : ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 h, ‖w t u - w 0 0‖ ≤ 2*B*h)
    (samples : ‖a - ((f h h - f h 0) - (f 0 h - f 0 0))‖ ≤ 4*ε) :
    ‖a - (h*h) • w 0 0‖ ≤ 4*ε + 2*B*h*h*h :=
  rectangle hh hh df dp bend samples
end Probes

section Completion
variable {n d : ℕ}
abbrev Rect (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ

/-- `T` is the projected tangent, `D` the derivative of its covector,
`P` a left inverse. Only the normal-normal block is freely chosen. -/
def complete (T D : Rect n d) (P : Rect d n) (C : Rect n n) : Rect n n :=
  let R := 1 - T * P
  D * P + Pᵀ * Dᵀ * R + Rᵀ * C * R

theorem tangent (T D : Rect n d) (P : Rect d n) (C : Rect n n) (pin : P*T = 1) :
    complete T D P C * T = D := by
  have zero : (1 - T*P)*T = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, pin, Matrix.one_mul, Matrix.mul_one, sub_self]
  unfold complete
  dsimp only
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc D, pin, Matrix.mul_one,
    Matrix.mul_assoc (_ * Dᵀ) _ T, zero, Matrix.mul_zero, Matrix.mul_assoc _ _ T,
    zero, Matrix.mul_zero, add_zero, add_zero]

theorem symmetric (T D : Rect n d) (P : Rect d n) (C : Rect n n)
    (iso : Tᵀ * D = Dᵀ * T) (symm : Cᵀ = C) :
    (complete T D P C)ᵀ = complete T D P C := by
  let R := 1 - T*P
  have middle : (Pᵀ * Dᵀ * T * P)ᵀ = Pᵀ * Dᵀ * T * P := by
    simp only [transpose_mul,transpose_transpose]
    rw [← Matrix.mul_assoc Tᵀ D,iso]
    simp only [Matrix.mul_assoc]
  have normal : (Rᵀ*C*R)ᵀ = Rᵀ*C*R := by
    simp only [transpose_mul,transpose_transpose,symm,Matrix.mul_assoc]
  change (D*P + Pᵀ*Dᵀ*R + Rᵀ*C*R)ᵀ = _
  rw [transpose_add,normal]
  change _ = D*P + Pᵀ*Dᵀ*R + Rᵀ*C*R
  have expand : Pᵀ*Dᵀ*R = Pᵀ*Dᵀ - Pᵀ*Dᵀ*T*P := by
    unfold R
    rw [mul_sub,mul_one,Matrix.mul_assoc (Pᵀ*Dᵀ)]
  rw [expand, transpose_add, transpose_sub, middle, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose]
  abel

/-- In particular, the Hessian associated to *any* symplectic
linear extension is attained by the family. -/
theorem reproduce (T : Rect n d) (P : Rect d n) (H : Rect n n) (symm : Hᵀ = H) :
    complete T (H*T) P H = H := by
  unfold complete
  dsimp only
  rw [transpose_mul,symm,transpose_sub,transpose_one,transpose_mul,
    sub_mul,one_mul,sub_mul,Matrix.mul_assoc Pᵀ Tᵀ H]
  rw [mul_sub H,mul_one,← Matrix.mul_assoc H T]
  abel
end Completion

/-- Restrict an affine matrix pencil to one coordinate at a time.
Any nonsingular real witness gives a nonsingular small integer choice;
no search over a continuum of symplectic extensions is needed. -/
theorem menu {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Block n) (L : (ι → ℂ) →ₗ[ℂ] Block n) {x : ι → ℂ}
    (good : det (A + L x) ≠ 0) :
    ∃ y : ι → ℂ, det (A + L y) ≠ 0 ∧ ∀ i, ∃ k : Fin (n+1), y i = node k := by
  suffices go : ∀ S : Finset ι, ∃ y : ι → ℂ, det (A + L y) ≠ 0 ∧
      ∀ i ∈ S, ∃ k : Fin (n+1), y i = node k by
    simpa using go Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x,good,by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨y,ok,old⟩ := ih
    let e : ι → ℂ := Pi.single i 1
    let v := y - y i • e
    let B := A + L v
    have some_node : ∃ k : Fin (n+1), det (node k • L e + B) ≠ 0 := by
      by_contra! all
      have bd := sample_bound B (L e) (y i) (e := 0) (fun j => by simp [all j])
      have eq : y i • L e + B = A + L y := by
        unfold B v
        rw [map_sub,map_smul]
        abel
      rw [at_shear,eq,zero_mul] at bd
      exact (norm_pos_iff.mpr ok).not_ge bd
    obtain ⟨k,hk⟩ := some_node
    refine ⟨v + node k • e, ?_, ?_⟩
    · rw [map_add,map_smul,← add_assoc,add_comm (A + L v)]
      exact hk
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨k, by simp [v,e]⟩
      · have ne : j ≠ i := by rintro rfl; contradiction
        simpa [v,e,Pi.single_eq_of_ne ne] using old j hj

end ThreeBody.EndpointConstraint
