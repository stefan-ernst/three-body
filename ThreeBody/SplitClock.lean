module

public import ThreeBody.KickClock
public import ThreeBody.SplitNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-135. Charge action drift before integrating frequency drift.
Unlike the one-action clock, the midpoint uses its own two actions. -/
@[expose] public noncomputable section
namespace ThreeBody.Split
open Kick (turn unit transport)
open Complex Set

variable {M D a b c δ : ℝ} {u v f g : ℝ → ℂ} {ω : ℝ → ℝ}

theorem drift (hm : 0 ≤ M) (hd : 0 ≤ D)
    (field : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (ω t * I * u t + f t) t ∧
      ‖u t‖ ≤ M ∧ ‖f t‖ ≤ D) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    |‖u s‖^2 - ‖u 0‖^2| ≤ 2*M*D := by
  have der (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun x => ‖u x‖^2) (2 * inner ℝ (u t) (f t)) (Icc 0 1) t := by
    apply ((field t ht).1.norm_sq.congr_deriv ?_).hasDerivWithinAt
    rw [inner_add_right,Complex.inner]
    simp
    ring
  have bd (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖2 * inner ℝ (u t) (f t)‖ ≤ 2*M*D := by
    obtain ⟨_,hu,hf⟩ := field t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
      (mul_le_mul hu hf (norm_nonneg _) hm)) (by norm_num)
  have le := norm_image_sub_le_of_norm_deriv_le_segment' der bd s hs
  rw [Real.norm_eq_abs,sub_zero] at le
  exact le.trans (mul_le_of_le_one_right (by positivity) hs.2)

def angle (c a b : ℝ) (x y : ℂ) := c - a*‖x‖^2 - b*‖y‖^2
def cost (M D L : ℝ) := D + L*(2*M*D)*M

theorem shear {x y X Y : ℂ}
    (hx : |‖X‖^2 - ‖x‖^2| ≤ 2*M*D) (hy : |‖Y‖^2 - ‖y‖^2| ≤ 2*M*D) :
    |angle c a b X Y - angle c a b x y| ≤ (|a|+|b|)*(2*M*D) := by
  unfold angle
  rw [show c-a*‖X‖^2-b*‖Y‖^2-(c-a*‖x‖^2-b*‖y‖^2) =
    -(a*(‖X‖^2-‖x‖^2)+b*(‖Y‖^2-‖y‖^2)) by ring,abs_neg,add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

/-- No frequency or action control is required along the path. The
second mode may have any real angular speed, including at zeros. -/
theorem predict (hm : 0 ≤ M) (hd : 0 ≤ D)
    (first : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt u (angle c a b (u t) (v t) * I * u t + f t) t ∧
      ‖u t‖ ≤ M ∧ ‖f t‖ ≤ D)
    (second : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (ω t * I * v t + g t) t ∧
      ‖v t‖ ≤ M ∧ ‖g t‖ ≤ D) :
    ‖u 1 - turn (angle c a b (u 0) (v 0))*u 0‖ ≤ cost M D (|a|+|b|) := by
  let Δ (t : ℝ) := angle c a b (u t) (v t) - angle c a b (u 0) (v 0)
  apply transport (f := fun t => f t + Δ t * I * u t)
  · intro t ht
    apply (first t ht).1.congr_deriv
    unfold Δ
    rw [ofReal_sub]
    ring
  intro t ht
  obtain ⟨_,hu,hf⟩ := first t ht
  have h : |Δ t| ≤ (|a|+|b|)*(2*M*D) :=
    shear (drift hm hd first t ht) (drift hm hd second t ht)
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
  exact add_le_add hf (mul_le_mul h hu (norm_nonneg _) (by positivity))

/-- Convert the corrected longitude back to the physical frame.
Only the radial speed is needed at first order. The energy used
by the decoder may be the rational cubic truncation. -/
theorem longitude {E E₀ T K B Y : ℝ} {θ y h f : ℝ → ℝ}
    (zero : θ 0 = 0) (energy : |E-E₀| ≤ B)
    (speed : |y 1-Y| ≤ K)
    (ends : |h 0 + 2*y 0| ≤ K ∧ |h 1 + 2*y 1| ≤ K)
    (field : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => θ s + h s) (T*(1-3/2*E)+f t) t ∧ |f t| ≤ D) :
    |θ 1 - (T*(1-3/2*E₀) + 2*(Y-y 0))| ≤ D + 3/2*|T| * B + 4*K := by
  let u (t : ℝ) := θ t + h t - T*(1-3/2*E)*t
  have le : ‖u 1-u 0‖ ≤ D := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := f)
    · intro t ht
      exact (((field t ht).1.fun_sub ((hasDerivAt_id' t).const_mul
        (T*(1-3/2*E)))).congr_deriv (by ring)).hasDerivWithinAt
    · intro t ht
      rw [Real.norm_eq_abs]
      exact (field t (Ico_subset_Icc_self ht)).2
  have diff := mul_le_mul_of_nonneg_left energy (abs_nonneg T)
  rw [← abs_mul] at diff
  unfold u at le
  rw [Real.norm_eq_abs,zero] at le
  obtain ⟨l,r⟩ := ends
  rw [abs_le] at le diff speed l r ⊢
  constructor <;> linarith

private theorem chord (s t : ℝ) : ‖turn s - turn t‖ ≤ |s-t| := by
  rw [show turn s - turn t = (turn (s-t) - 1)*turn t by
    unfold turn
    rw [sub_mul,one_mul,← exp_add,← add_mul,← ofReal_add,sub_add_cancel],
    norm_mul,unit,mul_one]
  unfold turn
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Remove the near-identity changes at both ends. In particular,
the evaluator may use *raw* actions for the two small modes. -/
theorem raw {x y X Y z Z : ℂ} {B : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D)
    (near : ‖X-x‖ ≤ D ∧ ‖Y-y‖ ≤ D ∧ ‖Z-z‖ ≤ D)
    (box : ‖X‖ ≤ M ∧ ‖Y‖ ≤ M ∧ ‖x‖ ≤ M ∧ ‖y‖ ≤ M)
    (link : ‖Z-turn (angle c a b X Y)*X‖ ≤ B) :
    ‖z-turn (angle c a b x y)*x‖ ≤ B + D + cost M D (|a|+|b|) := by
  obtain ⟨nx,ny,nz⟩ := near
  obtain ⟨hX,hY,hx,hy⟩ := box
  have diff (p q : ℂ) (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (h : ‖p-q‖ ≤ D) :
      |‖p‖^2-‖q‖^2| ≤ 2*M*D := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖p‖+‖q‖ by positivity)]
    exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le ..).trans h)
      (abs_nonneg _) (by positivity)
  let U := turn (angle c a b X Y)
  let V := turn (angle c a b x y)
  have e : ‖(U-V)*x‖ ≤ (|a|+|b|)*(2*M*D)*M := by
    rw [norm_mul]
    exact mul_le_mul ((chord ..).trans (shear (diff X x hX hx nx) (diff Y y hY hy ny)))
      hx (norm_nonneg _) (by positivity)
  change ‖z-V*x‖ ≤ _
  rw [show z-V*x = (z-Z)+(Z-U*X)+(U*(X-x)+(U-V)*x) by ring]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans
  rw [norm_sub_rev z Z,norm_mul,show ‖U‖ = 1 from unit _,one_mul]
  change ‖Z-U*X‖ ≤ B at link
  unfold cost
  linarith

/-- The normalized axial transports of two rational, equal-energy
velocity launches are separated even after removing launch amplitude. -/
theorem separate {T s w : ℝ} (date : T*s^2 = 14) (hw : w^2 = 6) (pos : 0 < w) :
    3/2 < ‖turn (T*w*(1-axial ((s/5)^2) ((2*s/5)^2))) -
      turn (T*w*(1-axial ((s/11)^2) ((10*s/11)^2)))‖ := by
  let p := T*w*(1-axial ((s/5)^2) ((2*s/5)^2))
  let q := T*w*(1-axial ((s/11)^2) ((10*s/11)^2))
  let t := (p-q)/2
  have eq : t = 7*w*(8925/5152)*(96/3025) := by
    unfold t p q axial
    linear_combination w*(8925/5152)*(96/3025)/2 * date
  have lo : 94/100 ≤ t := by
    rw [eq]
    linarith [show 2449/1000 ≤ w by nlinarith]
  have hi : t ≤ 1 := by
    rw [eq]
    linarith [show w ≤ 5/2 by nlinarith]
  have at₀ : 0 ≤ t := by linarith
  have st := Real.sin_bound (x := t) (by rw [abs_of_nonneg at₀]; exact hi)
  rw [abs_of_nonneg at₀] at st
  have low : 3/4 < Real.sin t := by
    linarith [(abs_le.mp st).1,pow_le_one₀ (n := 3) at₀ hi,pow_le_one₀ (n := 5) at₀ hi]
  change 3/2 < ‖turn p - turn q‖
  rw [show turn p-turn q = (turn t - turn (-t))*turn ((p+q)/2) by
    unfold turn
    rw [sub_mul,← exp_add,← exp_add,← add_mul,← add_mul,← ofReal_add,← ofReal_add,
      show t+(p+q)/2 = p by unfold t; ring,show -t+(p+q)/2 = q by unfold t; ring],
    norm_mul,unit,mul_one]
  apply lt_of_lt_of_le _ (abs_im_le_norm _)
  rw [sub_im,turn,turn,exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,Real.sin_neg]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The two links can use different rounded rotations. Only the
action test on the first link is needed to pay for the frequency
change. The other mode is represented by `y,Y`. -/
theorem join {x X z y Y P Q S : ℂ} (hm : 0 ≤ M) (hd : 0 ≤ D) (cap : M ≤ 2)
    (hx : ‖x‖ ≤ M) (hX : ‖X‖ ≤ M)
    (dx : |‖X‖^2 - ‖x‖^2| ≤ 2*M*D) (dy : |‖Y‖^2 - ‖y‖^2| ≤ 2*M*D)
    (p : ‖turn (angle c a b x y)-P‖ ≤ δ)
    (q : ‖turn (angle c a b X Y)-Q‖ ≤ δ)
    (s : ‖turn (angle c a b x y)^2-S‖ ≤ δ)
    (left : ‖X-P*x‖ ≤ cost M D (|a|+|b|) - 6*δ)
    (right : ‖z-Q*X‖ ≤ cost M D (|a|+|b|) - 6*δ) :
    ‖z-S*x‖ ≤ cost M (2*D) (2*(|a|+|b|)) - 6*δ := by
  let U := turn (angle c a b x y)
  let V := turn (angle c a b X Y)
  have err : ‖(V-U)*X‖ ≤ (|a|+|b|)*(2*M*D)*M := by
    rw [norm_mul]
    exact mul_le_mul ((chord ..).trans (shear dx dy)) hX (norm_nonneg _) (by positivity)
  have h₁ := Kick.replace (y := X) (show ‖P-U‖ ≤ δ by rw [norm_sub_rev]; exact p)
    (hx.trans cap)
  have h₂ := Kick.replace (y := z) (show ‖Q-V‖ ≤ δ by rw [norm_sub_rev]; exact q)
    (hX.trans cap)
  apply (Kick.replace s (hx.trans cap)).trans
  change ‖z-U^2*x‖ + _ ≤ _
  rw [show z-U^2*x = (z-V*X)+(V-U)*X + U*(X-U*x) by ring]
  have h₃ := norm_add_le ((z-V*X)+(V-U)*X) (U*(X-U*x))
  rw [norm_mul,show ‖U‖ = 1 from unit _,one_mul] at h₃
  unfold cost at *
  linarith [norm_add_le (z-V*X) ((V-U)*X),norm_nonneg ((V-U)*X)]

end ThreeBody.Split
