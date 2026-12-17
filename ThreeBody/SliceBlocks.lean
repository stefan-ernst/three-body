module

public import ThreeBody.BitBlocks
public import ThreeBody.ShapeDrift
public import ThreeBody.TorusBlocks
public import ThreeBody.ReturnBoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-56 / R14c. Work in a physical-time rotation slice and sum
its angular speed before applying the group action. -/
@[expose] public section
noncomputable section
namespace ThreeBody.SliceBlocks

/-- Two rates of kinetic products expose the missing skew. The first
component has coefficient `-b`, the second `(a-c)/2`. -/
theorem kinetic {P W : ℝ → V3} {X Y : V3} {a b c t : ℝ}
    (hp : ∀ k, HasDerivAt (fun s => P s k) ((a • X + b • Y) k) t)
    (hw : ∀ k, HasDerivAt (fun s => W s k) ((b • X + c • Y) k) t) :
    let m := dot X (W t) + dot Y (P t)
    let d := dot X (W t) - dot Y (P t)
    HasDerivAt (fun s => dot (P s) (P s))
      (2*a*dot X (P t) + b*m - b*d) t ∧
    HasDerivAt (fun s => dot (P s) (W s))
      (b*(dot X (P t) + dot Y (W t)) + ((a+c)*m + (a-c)*d)/2) t := by
  constructor
  · apply (dot_deriv hp hp).congr_deriv
    simp [dot, Fin.sum_univ_three]
    ring
  · apply (dot_deriv hp hw).congr_deriv
    simp [dot, Fin.sum_univ_three]
    ring

theorem observe {a b c d u v : ℝ} (nonscalar : b ≠ 0 ∨ a ≠ c)
    (hu : u = -b*d) (hv : v = (a-c)*d) :
    (-b*u + (a-c)*v) / (b^2 + (a-c)^2) = d := by
  have pos : 0 < b^2 + (a-c)^2 := by
    rcases nonscalar with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  rw [div_eq_iff pos.ne', hu, hv]
  ring

/-- `x,y` are marker components, `r` the reciprocal of `x` and `v`
the unsliced rate of `y`. Both identities hold off the slice. -/
theorem slice_rows {x y r : ℝ → ℝ} {t u v : ℝ}
    (dx : HasDerivAt x u t) (dy : HasDerivAt y (v - r t * v * x t) t)
    (dr : HasDerivAt r (-(r t)^2 * u) t) :
    HasDerivAt y (-v * (r t * x t - 1)) t ∧
    HasDerivAt (fun s => r s * x s - 1) (-r t * u * (r t * x t - 1)) t := by
  constructor
  · apply dy.congr_deriv
    ring
  apply ((dr.fun_mul dx).sub_const 1).congr_deriv
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the symplectic space after transverse momentum removal, cut
by axial momentum and the marker. `a` is dual to the group tangent
`s`. The two cuts together have zero symplectic radical. -/
theorem slice_nondegenerate (ω : E →L[ℝ] E →L[ℝ] ℝ) (d : E →L[ℝ] ℝ)
    (nd : ∀ w, (∀ v, ω w v = 0) → w = 0) {s a u : E}
    (dual : ω s a = 1) (border : d s ≠ 0) (alt : ω s s = 0)
    (moment : ω u s = 0) (slice : d u = 0)
    (rad : ∀ w, ω s w = 0 → d w = 0 → ω u w = 0) : u = 0 := by
  have eq : u - ω u a • s = 0 := by
    apply nd
    intro v
    let w := v - ω s v • a
    have hw : ω s w = 0 := by simp [w, dual]
    have cut : d (w - (d w / d s) • s) = 0 := by
      simp [div_mul_cancel₀ _ border]
    have h := rad _ (by rw [map_sub, hw, map_smul, alt, smul_zero, sub_zero]) cut
    simp [moment, w] at h
    simp [mul_comm (ω u a), h]
  have e := sub_eq_zero.mp eq
  rw [e, map_smul, smul_eq_mul] at slice
  rw [e, (mul_eq_zero.mp slice).resolve_right border, zero_smul]

/-- The rank-one correction caused by a state-dependent angular
speed does not change the pairing on fixed momentum variations. -/
theorem pairing (ω : E →L[ℝ] E →L[ℝ] ℝ) {A : E →L[ℝ] E}
    (ham : ∀ u v, ω (A u) v + ω u (A v) = 0)
    {l e : ℝ → E} {s : E} {t a b : ℝ}
    (dl : HasDerivAt l (A (l t) - a • s) t)
    (de : HasDerivAt e (A (e t) - b • s) t)
    (hl : ω (l t) s = 0) (he : ω s (e t) = 0) :
    HasDerivAt (fun r => ω (l r) (e r)) 0 t := by
  rw [sub_eq_add_neg] at dl de
  simpa [hl, he] using LaunchRows.pairing ω ham dl de

/-- Reconstruct with a varying angular speed, including the signed
field in reverse time. -/
theorem reconstruct {Q : ℝ → E →L[ℝ] E} {x : ℝ → E} {t c : ℝ}
    {U : E →L[ℝ] E} {f : E → E}
    (dq : HasDerivAt Q (c • (Q t * U)) t)
    (dx : HasDerivAt x (f (x t) - c • U (x t)) t)
    (equiv : Q t (f (x t)) = f (Q t (x t))) :
    HasDerivAt (fun r => Q r (x r)) (f (Q t (x t))) t := by
  convert dq.clm_apply dx using 1
  simp [equiv]

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum a digit product over all addresses. Prefix restriction can
be applied by a comparison automaton before the contraction. -/
def total : {n : ℕ} → (Fin n → Bool → Matrix ι ι ℝ) → Matrix ι ι ℝ
  | 0, _ => 1
  | _ + 1, A => (∑ a, A 0 a) * total (Fin.tail A)

theorem sum_paths {n : ℕ} (A : Fin n → Bool → Matrix ι ι ℝ) :
    total A = ∑ w, BitBlocks.path A w := by
  induction n with
  | zero => simp [total, BitBlocks.path]
  | succ n ih =>
    rw [total, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum]
    simp [BitBlocks.path, Fin.consEquiv]

/-- Compare two addresses most significant bit first. -/
def before : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, w, j => if w 0 = j 0 then before (Fin.tail w) (Fin.tail j) else j 0

/-- Contract the strict prefix. Below a smaller first bit the tail
is unrestricted; along equality only one recursive prefix remains. -/
def earlier : {n : ℕ} → (Fin n → Bool → Matrix ι ι ℝ) → (Fin n → Bool) → Matrix ι ι ℝ
  | 0, _, _ => 0
  | _ + 1, A, j =>
    (if j 0 then A 0 false * total (Fin.tail A) else 0) +
      A 0 (j 0) * earlier (Fin.tail A) (Fin.tail j)

theorem sum_before {n : ℕ} (A : Fin n → Bool → Matrix ι ι ℝ) (j : Fin n → Bool) :
    earlier A j = ∑ w, if before w j then BitBlocks.path A w else 0 := by
  induction n with
  | zero => simp [earlier, before]
  | succ n ih =>
    rw [earlier, ih, sum_paths, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    cases h : j 0 <;>
      simp [before, BitBlocks.path, Fin.consEquiv, h, Matrix.mul_sum, mul_ite, add_comm]

open Set in
/-- Charge the angular error over the full horizon before reducing
the answer modulo a turn. -/
theorem angle_error {φ ψ : ℝ → ℝ} {a b : ℝ → ℝ} {T L r : ℝ}
    (ht : 0 ≤ T) (init : φ 0 = ψ 0)
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt φ (a t) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt ψ (b t) t)
    (err : ∀ t ∈ Ico 0 T, |a t - b t| ≤ L*r) :
    |φ T - ψ T| ≤ L*r*T := by
  have d t h := (dp t h).sub (dq t h)
  have bound := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := φ - ψ) (f' := a - b) (a := 0) (b := T) (C := L*r)
    (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun t h => by simpa [Real.norm_eq_abs] using err t h) T (right_mem_Icc.mpr ht)
  simpa [init, Real.norm_eq_abs] using bound

open Complex.HadamardThreeLines in
/-- Apply three-lines to the additive log stretch, not the multiplier.
At depth `1/m` an outer `exp(C*m)` bound loses only `exp C`. -/
theorem log_strip {f : ℂ → ℂ} {z : ℂ} {K C m : ℝ} (hk : 1 ≤ K) (hc : 0 ≤ C)
    (hz : z ∈ verticalClosedStrip 0 1) (depth : m*z.re ≤ 1)
    (hd : DiffContOnCl ℂ f (verticalStrip 0 1))
    (bounded : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ K)
    (farEdge : ∀ w : ℂ, w.re = 1 → ‖f w‖ ≤ Real.exp (C*m)) :
    ‖f z‖ ≤ K * Real.exp C := by
  have k : Real.exp (Real.log K) = K := Real.exp_log (lt_of_lt_of_le zero_lt_one hk)
  rw [← k, ← Real.exp_add]
  exact ReturnBoxes.thin_strip (Real.log_nonneg hk) hc hz depth hd bounded
    (by rwa [k]) farEdge

end ThreeBody.SliceBlocks
