module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-133. Two losses in converting an averaged system to a physical
endpoint: shear from the launch actions and the outer length scale. -/
@[expose] public noncomputable section
namespace ThreeBody.SecularClock
open Set

private theorem cubic {z R : ℝ} (hz : |z| ≤ R) (small : R ≤ 1/2) :
    |1/(1+z)^3 - (1-3*z)| ≤ 96*R^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (hz.trans small)
  have pos : 0 < 1+z := by linarith
  have low : (1/2:ℝ)^3 ≤ (1+z)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have eq : 1/(1+z)^3 - (1-3*z) = z^2*((6+8*z+3*z^2)/(1+z)^3) := by
    field_simp
    ring
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg z)]
  have num : |6+8*z+3*z^2| ≤ 12 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have q : |(6+8*z+3*z^2)/(1+z)^3| ≤ 96 := by
    rw [abs_div, abs_of_pos (pow_pos pos _)]
    apply (div_le_iff₀ (pow_pos pos _)).mpr
    linarith
  rw [mul_comm (96:ℝ)]
  exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2)
    q (abs_nonneg _) (sq_nonneg _)

/-- `z` is the fractional change of the averaged action relative to
the osculating launch value. `c` retains just the leading launch kick. -/
theorem action {T ω c A D : ℝ} {φ z u : ℝ → ℝ}
    (time : 0 ≤ T) (start : |z 0 - c| ≤ A) (drift : 0 ≤ D)
    (small : |c| + (A+D*T) ≤ 1/2)
    (dz : ∀ t ∈ Icc 0 T, HasDerivAt z (u t) t)
    (bound : ∀ t ∈ Icc 0 T, |u t| ≤ D)
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt φ (ω / (1+z t)^3) t) :
    |φ T - φ 0 - ω*(1-3*c)*T| ≤
      |ω| * (3*(A+D*T) + 96*(|c| + (A+D*T))^2)*T := by
  have dev (t) (ht : t ∈ Icc 0 T) : |z t - c| ≤ A+D*T := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (dz s hs).hasDerivWithinAt)
      (fun s hs => by simpa using bound s (Ico_subset_Icc_self hs)) t ht
    rw [Real.norm_eq_abs,sub_zero] at h
    linarith [abs_sub_le (z t) (z 0) c, mul_le_mul_of_nonneg_left ht.2 drift]
  let k := ω*(1-3*c)
  have step (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => φ s - k*s) (ω/(1+z t)^3-k) (Icc 0 T) t := by
    simpa using ((rate t ht).fun_sub ((hasDerivAt_id' t).const_mul k)).hasDerivWithinAt
      (s := Icc 0 T)
  have bd (t) (ht : t ∈ Ico 0 T) : ‖ω/(1+z t)^3-k‖ ≤
      |ω| * (3*(A+D*T) + 96*(|c| + (A+D*T))^2) := by
    have a := dev t (Ico_subset_Icc_self ht)
    have b : |z t| ≤ |c| + (A+D*T) := by
      simpa using (abs_add_le c (z t-c)).trans (add_le_add le_rfl a)
    rw [Real.norm_eq_abs, show ω/(1+z t)^3-k =
      ω*(1/(1+z t)^3-(1-3*c)) by unfold k; ring,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp a, abs_le.mp (cubic b small)]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' step bd T ⟨time,le_rfl⟩
  simpa [Real.norm_eq_abs,k,sub_right_comm (φ T) (ω*(1-3*c)*T)] using h

/-- Weight the outer error before applying Grönwall. An unweighted
estimate would lose the power of `d` needed for absolute positions. -/
theorem recoil {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x u : ℝ → E} {y v : ℝ → F} {T d K b M : ℝ}
    (time : 0 ≤ T) (scale : 0 < d) (small : d ≤ 1) (lip : 0 ≤ K)
    (initial : ‖x 0‖ ≤ M ∧ ‖y 0‖ ≤ d*M)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (v t) t)
    (defect : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ K*(‖x t‖+‖y t‖)+b ∧
      ‖v t‖ ≤ d*(K*(‖x t‖+‖y t‖)+b)) :
    ‖x T‖ ≤ gronwallBound M (2*K) b T ∧ ‖y T‖ ≤ d*gronwallBound M (2*K) b T := by
  let f := fun t => (x t,d⁻¹ • y t)
  let g := fun t => (u t,d⁻¹ • v t)
  have df (t) (ht : t ∈ Icc 0 T) : HasDerivAt f (g t) t :=
    (dx t ht).prodMk ((dy t ht).const_smul d⁻¹)
  have pair (a : E) (b : F) (r : ℝ) :
      ‖(a,d⁻¹ • b)‖ ≤ r ↔ ‖a‖ ≤ r ∧ ‖b‖ ≤ d*r := by
    simp only [Prod.norm_def, norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr scale),
      max_le_iff, inv_mul_le_iff₀ scale]
  apply (pair _ _ _).mp
  suffices ‖f T‖ ≤ gronwallBound M (2*K) b (T-0) by simpa [f] using this
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ((pair _ _ _).mpr initial) ?_ T ⟨time,le_rfl⟩
  intro t ht
  obtain ⟨hx,hy⟩ := (pair (x t) (y t) ‖f t‖).mp le_rfl
  have sum : ‖x t‖+‖y t‖ ≤ 2*‖f t‖ := by
    linarith [mul_le_of_le_one_left (norm_nonneg (f t)) small]
  apply le_trans ((pair _ _ _).mpr (defect t (Ico_subset_Icc_self ht)))
  linarith [mul_le_mul_of_nonneg_left sum lip]

open scoped RealInnerProductSpace

/-- The magnitude of the outer momentum need not dominate the
unscaled inner momentum. Only its *weighted* recoil must be small. -/
theorem nonradial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H H₀ h h₀ : E} {r B σ : ℝ} (pos : 0 < r)
    (total : H + r • h = H₀ + r • h₀) (outer : ‖H‖ = ‖H₀‖)
    (live : 0 < ‖H₀‖) (tilt : σ*‖H₀‖ ≤ |⟪H₀,h₀⟫|)
    (launch : ‖h₀‖ ≤ B) (cap : ‖h‖ ≤ B) (small : r*B^2 ≤ σ*‖H₀‖) :
    σ/2 ≤ ‖h‖ := by
  have eq := congrArg (fun x => ‖x‖^2) total
  simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos pos,outer] at eq
  have step : 2*(⟪H₀,h₀⟫ - ⟪H,h⟫) = r*(‖h‖^2 - ‖h₀‖^2) := by
    apply mul_left_cancel₀ pos.ne'
    linarith
  have diff : |‖h‖^2 - ‖h₀‖^2| ≤ B^2 := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg ‖h‖, sq_nonneg ‖h₀‖,
      pow_le_pow_left₀ (norm_nonneg _) cap 2, pow_le_pow_left₀ (norm_nonneg _) launch 2]
  have shift := congrArg (fun x : ℝ => |x|) step
  simp only [abs_mul,abs_of_pos pos,abs_of_pos (by norm_num : (0:ℝ) < 2)] at shift
  have hit := abs_real_inner_le_norm H h
  rw [outer] at hit
  apply le_of_mul_le_mul_right _ live
  linarith [abs_sub_abs_le_abs_sub ⟪H₀,h₀⟫ ⟪H,h⟫, mul_le_mul_of_nonneg_left diff pos.le]

end ThreeBody.SecularClock
