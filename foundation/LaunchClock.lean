module

public import ThreeBody.SpatialKeplerAxes
public import ThreeBody.SpatialKeplerInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control a perturbed Kepler clock with the *initial* frequency.
The comparison angle contains the current sine coordinate, but this
unknown is eliminated by inversion of the launch mean anomaly. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor
open Space.Tidal.Scattering Real Set

private theorem unitMul {x y a : ℝ} (h : |x| ≤ 1) (k : |y| ≤ a) : |x*y| ≤ a := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans k

private theorem rotate {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) (u : ℝ) :
    |turn x y u| ≤ a+b ∧ |side x y u| ≤ a+b := by
  simp only [turn,side,smul_eq_mul]
  have n : |-sin u| ≤ 1 := by rw [abs_neg]; exact abs_sin_le_one _
  exact ⟨(abs_add_le ..).trans (add_le_add (unitMul (abs_cos_le_one _) h)
    (unitMul (abs_sin_le_one _) k)),(abs_add_le ..).trans
    (add_le_add (unitMul n h) (unitMul (abs_cos_le_one _) k))⟩

private theorem travel {f : ℝ → ℝ} {T d : ℝ} (ht : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 T, ∃ v, HasDerivAt f v s ∧ |v| ≤ d) :
    |f T-f 0| ≤ d*T := by
  have k (s) (hs : s ∈ Icc 0 T) := (h s hs).choose_spec
  have a := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=deriv f) (C:=d)
    (fun s hs => (k s hs).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun s hs => by rw [(k s hs).1.deriv,Real.norm_eq_abs]; exact (k s hs).2)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht] using a

structure Clock (p q : ℝ → ℝ) (ν δ T : ℝ) : Prop where
  rates : ∀ s ∈ Icc 0 T, ∃ w n r d : ℝ,
    HasDerivAt p (w*q s+r) s ∧ HasDerivAt q (-w*p s+d) s ∧
    w*q s = w-n ∧ |p s| ≤ 1 ∧ |q s| ≤ 1 ∧
    |r| ≤ 256*δ ∧ |d| ≤ 256*δ ∧ |n-ν| ≤ 256*δ

variable {p q : ℝ → ℝ} {ν δ T : ℝ}

def angle (p : ℝ → ℝ) (ν s : ℝ) := ν*s + p s - p 0

theorem Clock.axes (h : Clock p q ν δ T) (ht : 0 ≤ T) :
    |p T - turn (p 0) (q 0) (angle p ν T)| ≤ 3072*δ*T ∧
    |q T - side (p 0) (q 0) (angle p ν T)| ≤ 3072*δ*T := by
  let θ := angle p ν
  let a := fun s => turn (p s) (q s) (-θ s)
  let b := fun s => side (p s) (q s) (-θ s)
  have rates (s) (hs : s ∈ Icc 0 T) :
      (∃ v, HasDerivAt a v s ∧ |v| ≤ 1536*δ) ∧
      (∃ v, HasDerivAt b v s ∧ |v| ≤ 1536*δ) := by
    obtain ⟨w,n,r,d,hp,hq,e,x,y,hr,hd,hn⟩ := h.rates s hs
    let err := r-(n-ν)
    have he : |err| ≤ 512*δ := (abs_sub ..).trans (by linarith)
    have hz : HasDerivAt θ (w+err) s := by
      convert! ((((hasDerivAt_id' s).const_mul ν).add hp).sub_const (p 0)) using 1
      unfold err
      linarith
    have u := turn_cancel (ω:=fun _ => w) (ε:=fun _ => err) (F:=p) (G:=q) hp hq hz
    have v := side_cancel (ω:=fun _ => w) (ε:=fun _ => err) (F:=p) (G:=q) hp hq hz
    obtain ⟨m,l⟩ := rotate hr hd (-θ s)
    obtain ⟨i,j⟩ := rotate x y (-θ s)
    refine ⟨⟨_,u,?_⟩,⟨_,v,?_⟩⟩
    · apply (abs_sub ..).trans
      rw [smul_eq_mul,abs_mul]
      linarith only [m,mul_le_mul he j (abs_nonneg _) ((abs_nonneg _).trans he)]
    · apply (abs_add_le ..).trans
      rw [smul_eq_mul,abs_mul]
      linarith only [l,mul_le_mul he i (abs_nonneg _) ((abs_nonneg _).trans he)]
  have ea := travel ht (fun s hs => (rates s hs).1)
  have eb := travel ht (fun s hs => (rates s hs).2)
  rw [show a 0 = p 0 by simp [a,θ,angle,turn]] at ea
  rw [show b 0 = q 0 by simp [b,θ,angle,side]] at eb
  have h₁ : turn (a T-p 0) (b T-q 0) (θ T) = p T-turn (p 0) (q 0) (θ T) := by
    have eq : turn (a T) (b T) (θ T) = p T := turn_inverse ..
    simp only [turn,smul_eq_mul] at eq ⊢
    linarith
  have h₂ : side (a T-p 0) (b T-q 0) (θ T) = q T-side (p 0) (q 0) (θ T) := by
    have eq : side (a T) (b T) (θ T) = q T := side_inverse ..
    simp only [side,smul_eq_mul] at eq ⊢
    linarith
  have h₃ := rotate ea eb (θ T)
  rw [h₁,h₂,show 1536*δ*T+1536*δ*T = 3072*δ*T by ring] at h₃
  exact h₃

theorem Clock.read (h : Clock p q ν δ T) (ht : 0 ≤ T) (l : Ellipse)
    (hp : l.p = p 0) (hq : l.q = q 0) (low : 1/4 ≤ l.lower) (u : ℝ) :
    |q T-l.fall u| ≤ 27648*δ*T + 8*|l.mean u-(ν*T-l.p)| := by
  let θ := angle p ν T
  have ax := h.axes ht
  have hm : |l.mean θ-(ν*T-l.p)| ≤ 3072*δ*T := by
    rw [Ellipse.mean,Ellipse.rise,hp,hq]
    convert ax.1 using 2
    unfold θ angle
    ring
  have da := l.inverse_bound θ u
  rw [le_div_iff₀ l.floor_pos] at da
  have angleErr := abs_sub_le (l.mean θ) (ν*T-l.p) (l.mean u)
  rw [abs_sub_comm (ν*T-l.p)] at angleErr
  have fa : |l.fall θ-l.fall u| ≤ 2*|θ-u| := by
    have j := unitMul l.frame.bounds.2.2.1 (abs_sin_sub_sin_le θ u)
    have k := unitMul l.frame.bounds.2.2.2 (abs_cos_sub_cos_le θ u)
    rw [show l.fall θ-l.fall u = l.q*(cos θ-cos u) - l.p*(sin θ-sin u) by
      simp only [Ellipse.fall,side,smul_eq_mul]; ring]
    exact (abs_sub ..).trans (by linarith)
  have qθ : |q T-l.fall θ| ≤ 3072*δ*T := by rw [Ellipse.fall,hp,hq]; exact ax.2
  linarith only [abs_sub_le (q T) (l.fall θ) (l.fall u),qθ,fa,da,hm,angleErr,
    mul_le_mul_of_nonneg_left low (abs_nonneg (θ-u))]

end ThreeBody.Foundation.Survivor
