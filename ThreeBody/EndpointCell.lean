module

public import ThreeBody.EndpointChart
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! R19b. Normalized coordinates for a common generating phase. The
projection and the generated launch map use the same inverse test. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointCell
open Set Matrix
open scoped NNReal ComplexConjugate

/-- Initial graph test on the *complex* launch polydisk. `s` is the
principal square root of the bilinear squared gap. The same real-part
and coefficient tests as in the real checker suffice. -/
theorem reciprocal {s w : ℂ} {b δ : ℝ} (hb : 0 < b)
    (gap : b^2 ≤ (s^2).re) (branch : 0 ≤ s.re) (hw : 0 ≤ w.re)
    (defect : ‖s^2*w^2 - 1‖ ≤ b*δ) : ‖s⁻¹ - w‖ ≤ δ := by
  have hs : b ≤ s.re := by
    rw [sq s, Complex.mul_re] at gap
    nlinarith [sq_nonneg s.im]
  have nz : s ≠ 0 := by
    rintro rfl
    simp at hs
    exact hb.not_ge hs
  have lower : b ≤ ‖s * (1 + s*w)‖ := by
    rw [norm_mul, ← Complex.norm_conj s, ← norm_mul]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [mul_add, mul_one, ← mul_assoc, Complex.conj_mul', Complex.add_re,
      Complex.conj_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact hs.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hw))
  have eq : (s⁻¹ - w) * (s * (1 + s*w)) = -(s^2*w^2 - 1) := by
    field_simp
    ring
  rw [← neg_neg (s^2*w^2 - 1), ← eq, norm_neg, norm_mul] at defect
  exact le_of_mul_le_mul_left ((mul_comm b _).le.trans
    ((mul_le_mul_of_nonneg_left lower (norm_nonneg _)).trans defect)) hb

/-- Undoing a simultaneous shear preserves the vanishing of the
pullback of the difference of the endpoint symplectic forms. Here
`W` differentiates the sheared base, `Y` the conjugate rows, and
`Wᵀ * Y` is the Hessian in normalized coordinates. -/
theorem unshear {n : ℕ} (W Y : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (h : Wᵀ * Y = Yᵀ * W) :
    (W - s • Y)ᵀ * Y = Yᵀ * (W - s • Y) := by
  rw [transpose_sub, transpose_smul, sub_mul, Matrix.smul_mul, mul_sub,
    Matrix.mul_smul, h]

/-- Because the graph includes the input rows, a bound on the whole
momentum slope also bounds the inverse of the projected differential.
All variables are norms except the scalar constants `s,C`. -/
theorem inverse_gain {a x y w s C : ℝ} (launch : a ≤ x+y)
    (base : x ≤ w + s*y) (slope : y ≤ C*w) (hs : 0 ≤ s) :
    a ≤ (1 + (s+1)*C)*w := by
  linarith [mul_le_mul_of_nonneg_left slope hs]

/-- The *right* residual controls the physical Hessian without paying
the condition number of the normalization. Use `Y = D_z Y` for the
Hessian and `Y = hL` for the inverse projection. -/
theorem right_solve {R : Type*} [NormedRing R] [CompleteSpace R]
    (D J K Y : R) (jk : J*K = 1) (kj : K*J = 1)
    (small : ‖(D-J)*K‖ ≤ 1/4) :
    ∃! H, H*D = Y ∧ ‖H‖ ≤ (4/3) * ‖Y*K‖ := by
  let E := (D-J)*K
  let f := fun H => Y*K - H*E
  have ctr : ContractingWith (1/4 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [sub_sub_sub_cancel_left, norm_sub_rev, ← sub_mul]
    push_cast
    exact (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left small
      (norm_nonneg (x-y))).trans_eq (mul_comm ..))
  have fixed (H : R) : Function.IsFixedPt f H ↔ H*D = Y := by
    change Y*K - H*((D-J)*K) = H ↔ _
    rw [sub_mul, jk, mul_sub, mul_one, sub_sub_eq_add_sub, add_comm, add_sub_assoc,
      add_eq_left, sub_eq_zero, ← mul_assoc]
    constructor
    · intro h
      simpa only [mul_assoc, kj, mul_one] using congrArg (· * J) h.symm
    · intro h
      rw [h]
  let H := ctr.fixedPoint f
  have eq : H*D = Y := (fixed H).mp ctr.fixedPoint_isFixedPt
  refine ⟨H, ⟨eq, ?_⟩, fun x hx => ctr.fixedPoint_unique ((fixed x).mpr hx.1)⟩
  have est : ‖H‖ ≤ ‖Y*K‖ / (1 - 1/4) := by
    simpa [dist_eq_norm, f, H] using ctr.dist_fixedPoint_le 0
  exact est.trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E]

/-- `G` maps a normalized phase parameter to a normalized launch.
The two inequalities can be tested by coefficient sums on radius two. -/
structure Near (G : E → E) : Prop where
  size : ∀ w, ‖w‖ ≤ 2 → ‖G w - w‖ ≤ 1/2
  lip : ∀ w, ‖w‖ ≤ 2 → ∀ v, ‖v‖ ≤ 2 →
    ‖(G w - w) - (G v - v)‖ ≤ (1/2) * ‖w - v‖

variable {G : E → E}

theorem Near.inverse [CompleteSpace E] (h : Near G) {z : E} (hz : ‖z‖ ≤ 1) :
    ∃! w, ‖w‖ ≤ 2 ∧ G w = z := by
  let S := Metric.closedBall (0 : E) 2
  have mem (x : E) : x ∈ S ↔ ‖x‖ ≤ 2 := by simp [S, Metric.mem_closedBall]
  have : Nonempty S := ⟨⟨0, (mem _).mpr (by simp)⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let f : S → S := fun x => ⟨z - (G x - x), (mem _).mpr (by
    have hx := h.size x ((mem _).mp x.property)
    exact (norm_sub_le ..).trans (by linarith))⟩
  have ctr : ContractingWith (1/2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (z - (G x - x.val)) (z - (G y - y.val)) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, dist_eq_norm]
    simpa using h.lip x ((mem _).mp x.property) y ((mem _).mp y.property)
  have fixed (x : S) : Function.IsFixedPt f x ↔ G x = z := by
    change f x = x ↔ _
    rw [Subtype.ext_iff]
    change z - (G x - x.val) = x.val ↔ _
    rw [sub_eq_iff_eq_add, add_sub_cancel, eq_comm]
  let w := ctr.fixedPoint f
  refine ⟨w, ⟨(mem _).mp w.property, (fixed w).mp ctr.fixedPoint_isFixedPt⟩, ?_⟩
  rintro x ⟨hx,hxz⟩
  let v : S := ⟨x,(mem _).mpr hx⟩
  exact congrArg Subtype.val (ctr.fixedPoint_unique ((fixed v).mpr hxz))

/-- Converts the residual of a dyadic readout to a parameter error.
No precision cost proportional to geometric flight duration occurs here. -/
theorem Near.residual (h : Near G) {x y : E} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖x - y‖ ≤ 2 * ‖G x - G y‖ := by
  have a := norm_sub_le (G x - G y) ((G x - x) - (G y - y))
  rw [show G x - G y - (G x - x - (G y - y)) = x - y by abel] at a
  linarith [h.lip x hx y hy]

/-- Transfer a checked state enclosure to the map generated by a
single scalar polynomial. Comparison is at its *generated* launch. -/
theorem realizes [CompleteSpace E] {F : Type*} [MetricSpace F] (h : Near G)
    (out approx physical : E → F) {ε δ : ℝ}
    (defect : ∀ w, ‖w‖ ≤ 2 → dist (out w) (approx (G w)) ≤ ε)
    (sound : ∀ z, ‖z‖ ≤ 1 → dist (approx z) (physical z) ≤ δ)
    {z : E} (hz : ‖z‖ ≤ 1) :
    ∃! w, ‖w‖ ≤ 2 ∧ G w = z ∧ dist (out w) (physical z) ≤ ε + δ := by
  obtain ⟨w, ⟨hw, eq⟩, un⟩ := h.inverse hz
  refine ⟨w, ⟨hw, eq, ?_⟩, fun v hv => un v ⟨hv.1,hv.2.1⟩⟩
  have a := defect w hw
  rw [eq] at a
  exact (dist_triangle _ (approx z) _).trans (add_le_add a (sound z hz))

end ThreeBody.EndpointCell
