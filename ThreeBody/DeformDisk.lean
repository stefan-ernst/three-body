module

public import ThreeBody.CouplingPicard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the two initial speeds and gravity together. In the existing
radius-two parameter use w=2z/3, so the endpoint is strictly interior. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Metric Set

def w (z : ℂ) := 2/3*z
def launch (z : ℂ) : V := (5-2*w z,5+2*w z)
def target : ℂ := 3/2
theorem full : w target = 1 := by norm_num [w,target]
theorem inside : target ∈ D := by
  rw [mem_ball,dist_zero_right,target,norm_div]
  norm_num

variable {z : ℂ} {u : ℝ → V} {t : ℝ}
theorem strength (hz : z ∈ D) : ‖w z‖ ≤ 4/3 := by
  rw [w,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith [normD hz]

theorem subdisk (hz : z ∈ D) : w z ∈ D := by
  rw [mem_ball,dist_zero_right]
  linarith [strength hz]

def Close (z : ℂ) (p : V) (r : ℝ) :=
  ‖p.1-(↑(1+4*r:ℝ)-2*w z*r)‖ ≤ 9/20*r ∧
  ‖p.2-(↑(1+4*r:ℝ)+2*w z*r)‖ ≤ 3/4*r

-- Retain the signed linear term. Bounding both centers by a + ‖d‖
-- simultaneously would overcharge the perturbations of the squared leg.
private theorem center {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {d : ℂ}
    (hd : ‖d‖ ≤ 8/3*r) :
    ‖↑(1+4*r:ℝ)+d‖ ≤ 1+4*r+d.re+3/4*r := by
  have h := hr.1
  have e := (abs_le.mp ((Complex.abs_re_le_norm d).trans hd)).1
  apply le_of_sq_le_sq _ (by linarith)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  have m := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm,Complex.normSq_apply] at m
  nlinarith [sq_nonneg (d.re+3/4*r),mul_nonneg h (sub_nonneg.mpr hr.2)]

private theorem perturb {a x : ℂ} {b m : ℝ} (h : ‖x-a‖ ≤ b) (ha : ‖a‖ ≤ m) :
    ‖x‖ ≤ m+b ∧ (a^2).re-b*(2*m+b) ≤ (x^2).re := by
  have hb := (norm_nonneg _).trans h
  have hx := norm_add_le (x-a) a
  rw [sub_add_cancel] at hx
  have s : ‖a^2-x^2‖ ≤ b*(2*m+b) := by
    rw [sq_sub_sq,norm_mul,mul_comm,norm_sub_rev]
    exact mul_le_mul h (by linarith [norm_add_le a x]) (norm_nonneg _) hb
  have e := (Complex.re_le_norm _).trans s
  rw [Complex.sub_re] at e
  exact ⟨by linarith,by linarith⟩

theorem bounds {p : V} {r : ℝ} (hz : z ∈ D) (hr : r ∈ Icc (0:ℝ) 1)
    (h : Close z p r) :
    Safe p ∧ ‖w z • (F p).1‖ ≤ 2*(9/20)/(1+r)^2 ∧
      ‖w z • (F p).2‖ ≤ 2*(3/4)/(1+r)^2 := by
  have h0 := hr.1
  have h1 := hr.2
  let a := (↑(1+4*r:ℝ) : ℂ)
  let d := 2*w z*r
  have na : ‖a‖ = 1+4*r := Complex.norm_of_nonneg (by positivity)
  have nd : ‖d‖ ≤ 8/3*r := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg h0]
    nlinarith [strength hz]
  have xu : ‖p.1‖ ≤ 1+89/12*r := by
    have m := (perturb h.1 (norm_sub_le a d)).1
    linarith
  have yu : ‖p.2‖ ≤ 1+89/12*r := by
    have m := (perturb h.2 (norm_add_le a d)).1
    linarith
  have xl : 1+53/60*r ≤ ‖p.1‖ := by
    have e := norm_sub_norm_le (a-d) p.1
    rw [norm_sub_rev (a-d) p.1] at e
    change ‖p.1-(a-d)‖ ≤ _ ∧ _ at h
    linarith [h.1,norm_sub_norm_le a d]
  let q := 2+27/2*r+5*r^2
  have re : q ≤ (legSq p).re := by
    have ax : ‖a-d‖ ≤ 1+4*r-d.re+3/4*r := by
      simpa [sub_eq_add_neg,a] using center hr (d:=-d) (by rwa [norm_neg])
    have xs := (perturb h.1 ax).2
    have ys := (perturb h.2 (center hr nd)).2
    have e : ((a-d)^2).re+((a+d)^2).re = 2*(1+4*r)^2+2*(d^2).re := by
      rw [← Complex.add_re,show (a-d)^2+(a+d)^2=2*a^2+2*d^2 by ring]
      simp [a,sq,Complex.mul_re]
    have m : (d^2).re ≥ 2*d.re^2-(8/3*r)^2 := by
      have s := pow_le_pow_left₀ (norm_nonneg _) nd 2
      rw [Complex.sq_norm,Complex.normSq_apply] at s
      rw [sq d,Complex.mul_re]
      nlinarith
    rw [legSq,Complex.add_re]
    unfold q
    change ((a-d)^2).re-_ ≤ _ at xs
    change ((a+d)^2).re-_ ≤ _ at ys
    linarith [sq_nonneg (2*d.re-3/20*r),sq_nonneg r]
  have safe : Safe p := by
    refine ⟨by linarith,by unfold q at re; nlinarith,?_⟩
    rw [Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have low : q ≤ ‖L p‖^2 := by
    rw [← norm_pow,sqL]
    exact re.trans (Complex.re_le_norm _)
  have root : 141/100+31/10*r ≤ ‖L p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    apply le_trans _ low
    unfold q
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have leg {v : ℝ} (hv : v ≤ 1+89/12*r) :
      v/‖L p‖^3 ≤ 3/8/(1+r)^2 := by
    have pl : 0 < ‖L p‖ := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ ‖L p‖ 2]
    have pq : 0 ≤ q := by unfold q; positivity
    apply (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul low root (by positivity) (sq_nonneg _)) (by norm_num))
    unfold q
    linarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h1),sq_nonneg r]
  have base : 1/(4*‖p.1‖^2) ≤ 3/10/(1+r)^2 := by
    have px : 0 < ‖p.1‖ := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 93/100*(1+r))
      (by linarith : 93/100*(1+r) ≤ ‖p.1‖) 2]
  refine ⟨safe,?_,?_⟩
  · rw [norm_smul]
    apply (mul_le_mul (strength hz) (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans
    simp only [norm_div,norm_neg,norm_one,norm_mul,norm_pow,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (add_le_add base (leg xu))
      (by norm_num : (0:ℝ) ≤ 4/3)).trans_eq (by ring)
  · simp only [F,norm_smul,norm_div,norm_neg,norm_mul,norm_pow,Complex.norm_ofNat]
    rw [mul_div_assoc]
    exact (mul_le_mul (strength hz) (mul_le_mul_of_nonneg_left (leg yu) (by norm_num))
      (by positivity) (by norm_num)).trans_eq (by ring)

structure Fits (z : ℂ) (u : ℝ → V) : Prop where
  cont : ContinuousOn u ray
  near : ∀ t ≥ 0, Close z (u t) 1

private theorem axis {f : ℝ → ℂ} {a : ℂ} {b : ℝ} (hc : ContinuousOn f ray)
    (h : ∀ s ≥ 0, ‖f s-a‖ ≤ b) (ht : 0 ≤ t) :
    ‖(1+t)⁻¹ • ((1:ℂ)+prim f t)-(1+(a-1)*↑(t/(1+t):ℝ))‖ ≤ b*(t/(1+t)) := by
  have i := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=b) (f:=fun s => f s-a)
    (fun s hs => h s (by rw [uIoc_of_le ht] at hs; exact hs.1.le))
  rw [intervalIntegral.integral_sub (onArc hc le_rfl ht) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,abs_of_nonneg ht] at i
  have e : (1+t)⁻¹ • ((1:ℂ)+prim f t)-(1+(a-1)*↑(t/(1+t):ℝ)) =
      (1+t)⁻¹ • (prim f t-t • a) := by
    have nz : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ (1+t)⁻¹)).trans_eq (by ring)

theorem Fits.position (h : Fits z u) (ht : 0 ≤ t) : Close z (pos u t) (t/(1+t)) := by
  have a := axis (a:=5-2*w z) (b:=9/20) h.cont.fst (fun s hs => by
    have e := (h.near s hs).1; norm_num at e; exact e) ht
  have b := axis (a:=5+2*w z) (b:=3/4) h.cont.snd (fun s hs => by
    have e := (h.near s hs).2; norm_num at e; exact e) ht
  have i := onArc h.cont le_rfl ht
  have x : prim (fun s => (u s).1) t = (prim u t).1 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm i
  have y : prim (fun s => (u s).2) t = (prim u t).2 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm i
  rw [x] at a
  rw [y] at b
  constructor
  · convert a using 3 <;> simp [pos,start]
    ring
  · convert b using 3 <;> simp [pos,start]
    ring

theorem Fits.reg (h : Fits z u) (hz : z ∈ D) : Regular u :=
  ⟨h.cont,fun _ ht => (bounds hz (frac ht) (h.position ht)).1,
    fun _ ht => (bounds hz ⟨zero_le_one,le_rfl⟩ (h.near _ ht)).1.size⟩

theorem Fits.force (h : Fits z u) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖(acc (w z) u t).1‖ ≤ 2*(9/20)/(1+2*t)^2 ∧
    ‖(acc (w z) u t).2‖ ≤ 2*(3/4)/(1+2*t)^2 := by
  obtain ⟨_,x,y⟩ := bounds hz (frac ht) (h.position ht)
  have aux (v : ℂ) (k : ℝ) (hv : ‖v‖ ≤ k/(1+t/(1+t))^2) :
      ‖((1+t)^2)⁻¹ • v‖ ≤ k/(1+2*t)^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((1+t)^2)⁻¹)).trans_eq
    field_simp
    ring
  exact ⟨aux _ _ x,aux _ _ y⟩

theorem Fits.bound (h : Fits z u) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖acc (w z) u t‖ ≤ 8/(1+t)^2 := by
  have a := h.force hz ht
  rw [Prod.norm_def]
  exact max_le (a.1.trans (by gcongr <;> linarith)) (a.2.trans (by gcongr <;> linarith))

theorem Fits.next (h : Fits z u) (hz : z ∈ D) :
    Fits z (fun t => launch z + prim (acc (w z) u) t) := by
  have c := (h.reg hz).cont_acc (w z)
  refine ⟨continuousOn_const.add (prim_cont c),fun t ht => ?_⟩
  have i := onArc c le_rfl ht
  have a : prim (fun s => (acc (w z) u s).1) t = (prim (acc (w z) u) t).1 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm i
  have b : prim (fun s => (acc (w z) u s).2) t = (prim (acc (w z) u) t).2 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm i
  norm_num [Close,launch,← a,← b]
  exact ⟨impulse_le (k:=2) (by norm_num) (by norm_num) (fun _ hs => (h.force hz hs).1) ht,
    impulse_le (k:=2) (by norm_num) (by norm_num) (fun _ hs => (h.force hz hs).2) ht⟩

end ThreeBody.Escape.Coupling.Deform
