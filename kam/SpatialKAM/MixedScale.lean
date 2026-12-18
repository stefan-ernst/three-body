module

public import SpatialKAM.MixedKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sum of orthogonal projectors is the dot product. The exact
scaled identity is proved on a neighborhood before taking derivatives. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary KAM.Kepler Real Filter Gram
open scoped Topology

variable {t x y : ℝ}

private theorem bound (hx : |x| < 1/4) (u : ℝ) :
    1/2 < planeLength (point x u) ∧ planeLength (point x u) < 2 := by
  have hl : |x| < 1 := by linarith
  have he : |ecc x| < 1/2 := by
    have hh := (facts hl).2.1
    unfold K at hh
    have hs : x^2 < 1/16 := by nlinarith [abs_lt.mp hx]
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (x^2)]
  rw [position hl, coord_length hl]
  generalize anomaly x u = F
  have hm : |ecc x * cos F| < 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one F)).trans_lt he
  unfold jac
  constructor <;> linarith [abs_lt.mp hm]

theorem distance (ht : 0 < t) (ht' : t < 1/4) (hx : |x| < 1/4) (hy : |y| < 1/4)
    (φ : Fast) : 0 < sep t (point x (φ 0)) (point y (φ 1)) := by
  have h := abs_planeLength_sub_le (t^2 • point x (φ 0)) (point y (φ 1))
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ (neg_le_abs _)) h
  rw [planeLength_smul, abs_of_nonneg (sq_nonneg _)]
  nlinarith [(bound hy (φ 1)).1, mul_lt_mul_of_pos_left (bound hx (φ 0)).2 (sq_pos_of_pos ht)]

def part (t x y : ℝ) (i : Fin 2) (φ : Fast) :=
  point x (φ 0) i * point y (φ 1) i / sep t (point x (φ 0)) (point y (φ 1)) ^ 3

theorem combine (ht : 0 < t) (ht' : t < 1/4) (hx : |x| < 1/4) (hy : |y| < 1/4) :
    SecularForm.avg (part t x y 0) + SecularForm.avg (part t x y 1) =
      t^2 * SecularForm.avg (kernel (t, ![x,y])) := by
  have hx' : |x| < 1 := by linarith
  have hy' : |y| < 1 := by linarith
  have hX : Continuous (fun φ : Fast => point x (φ 0)) :=
    (continuous_point hx').comp (continuous_apply 0)
  have hY : Continuous (fun φ : Fast => point y (φ 1)) :=
    (continuous_point hy').comp (continuous_apply 1)
  have hD := distance ht ht' hx hy
  have hL : Continuous (fun φ : Fast => sep t (point x (φ 0)) (point y (φ 1))) := by
    have h := continuous_pi_iff.mp (((continuous_const (y := t^2)).smul hX).sub hY)
    simp only [sep, planeLength, planeSq_fin2]
    exact ((h 0 |>.pow 2).add ((h 1).pow 2)).sqrt
  have hp (i : Fin 2) : Continuous (part t x y i) :=
    ((continuous_pi_iff.mp hX i).mul (continuous_pi_iff.mp hY i)).div
      (hL.pow 3) fun φ => pow_ne_zero _ (hD φ).ne'
  let f := fun φ : Fast => planeDot (point x (φ 0)) (point y (φ 1)) / planeLength (point y (φ 1)) ^ 3
  obtain ⟨hf,h0⟩ := dipole hx' hy'
  have he (φ : Fast) : part t x y 0 φ + part t x y 1 φ =
      f φ + t^2 * kernel (t, ![x,y]) φ := by
    unfold part
    rw [← add_div, ← planeDot_fin2, cancel _ _ _ (hD φ) (point_pos hy' _)]
    rfl
  have hc : Continuous (fun φ => t^2 * kernel (t, ![x,y]) φ) :=
    (((hp 0).add (hp 1)).sub hf).congr fun φ => by
      change part t x y 0 φ + part t x y 1 φ - f φ = _
      rw [he, add_sub_cancel_left]
  rw [← add (hp 0) (hp 1), funext he, add hf hc, h0, zero_add, SecularForm.avg_const_mul]

theorem scale_position (ht : 0 < t) (x u : ℝ) :
    (poincare 1 1 (![u,√t*x], ![t,0])).1 = t^2 • point x u := by
  have hk : poincareK (![u,√t*x], ![t,0]) = poincareK (![u,x], ![1,0]) := by
    simp [poincareK, poincareGamma, mul_pow, sq_sqrt ht.le]
    field_simp
  have hv : poincareV (![u,√t*x], ![t,0]) = poincareV (![u,x], ![1,0]) := by
    have he : (√t*x)^2 / 2 / (2*t) = x^2 / 2 / 2 := by
      rw [mul_pow, sq_sqrt ht.le]; field_simp
    ext i
    fin_cases i <;> simp [poincareV, poincareGamma, he]
    rw [sqrt_div' _ ht.le]
    have := sqrt_pos.mpr ht
    field_simp
  simp only [point, poincare, poincareF, hk, hv, Matrix.cons_val_zero, one_pow, one_mul,
    div_one, one_smul]

def raw (v : Fast) (b : Bool) : Axial.W :=
  if b then (v,0,0) else (0,v,0)

private theorem projectors (ht : 0 < t) (ht' : t < 1/4) (hx : |x| < 1/4) (hy : |y| < 1/4)
    (b : Bool) :
    let v : Fast := ![√t*x,y]
    let A := t/2 * (1/K x + t/K y)
    Axial.mean (path t, raw v b) = A * SecularForm.avg (part t x y (if b then 1 else 0)) := by
  intro v A
  let w := raw v b
  let δ := if b then π/2 else 0
  have hsafe : Axial.safe (path t) w := by
    intro i u
    have hs : x^2 < 1 := by nlinarith [abs_lt.mp hx]
    have hr : y^2 < 1 := by nlinarith [abs_lt.mp hy]
    fin_cases i <;> cases b <;>
      simp [w, raw, v, poincareDom, poincareGamma, path, mul_pow, sq_sqrt ht.le, ht] <;>
      nlinarith
  have hp (φ : Fast) (i : Fin 2) :
      Axial.pos (path t) w i (φ + fun _ => δ) =
        rot δ (Axial.pos (path t) (0,v,0) i φ) := by
    have h0 : Axial.safe (path t) (0,v,0) := by
      intro j a
      have hs := hsafe j a
      cases b <;> simpa [w, raw, poincareDom, poincareGamma] using hs
    have he := congrArg Prod.fst (poincare_rotate (m := 1) (κ := 1) δ (h0 i (φ i)))
    refine Eq.trans ?_ he
    cases b <;> simp [w, raw, Axial.pos, rotBlock, rot, δ]
  have h₀ (φ : Fast) : Axial.pos (path t) (0,v,0) 0 φ = t^2 • point x (φ 0) :=
    scale_position ht x _
  have h₁ (φ : Fast) : Axial.pos (path t) (0,v,0) 1 φ = point y (φ 1) := rfl
  have hspin : relativeCoeff (Axial.spin (path t) w 0) (Axial.spin (path t) w 1) (0,0) *
      t^2 = A := by
    have he : Axial.spin (path t) w 0 = t * K x ∧ Axial.spin (path t) w 1 = K y := by
      cases b <;> simp [Axial.spin, w, raw, path, v, action, sq, K, mul_pow, sq_sqrt ht.le] <;> ring
    have := (facts (show |x| < 1 by linarith)).1
    have := (facts (show |y| < 1 by linarith)).1
    rw [he.1, he.2]
    unfold relativeCoeff action sq A
    dsimp
    field_simp
    ring
  have hw : w.2.2 = 0 := by cases b <;> rfl
  have he (φ : Fast) : Axial.kernel (path t) w (φ + fun _ => δ) =
      A * part t x y (if b then 1 else 0) φ := by
    let X := point x (φ 0)
    let Y := point y (φ 1)
    have hd : √(planeSq (rot δ (t^2 • X) - rot δ Y)) = sep t X Y := by
      have hsub (a b : Fast) : rot δ a - rot δ b = rot δ (a-b) := by
        ext i; fin_cases i <;> simp [rot] <;> ring
      rw [hsub]; exact planeLength_rot _ _
    have hm : rot δ (t^2 • X) 0 * rot δ Y 0 =
        t^2 * (X (if b then 1 else 0) * Y (if b then 1 else 0)) := by
      cases b <;> simp [rot, δ] <;> ring
    unfold X Y at hd hm
    simp only [Axial.kernel, Axial.weight, hw, hp, h₀, h₁, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, add_zero, hd, hm, part]
    rw [← hspin]
    have := distance ht ht' hx hy φ
    field_simp
    ring
  change SecularForm.avg (Axial.kernel (path t) w) = _
  rw [← SecularForm.avg_const_mul, ← funext he, SecularForm.avg, SecularForm.avg,
    cell_integral_add (Axial.periodic hsafe)]

def scaled (t : ℝ) (v : Fast) : Fast := ![v 0 / √t, v 1]

theorem scale (ht : 0 < t) (ht' : t < 1/4) (v : Fast) :
    (fun s : ℝ => Axial.mean (path t, s • ((v,0,0) : Axial.W)) +
      Axial.mean (path t, s • ((0,v,0) : Axial.W))) =ᶠ[𝓝 0]
    fun s => t^3/2 * B (t,s • scaled t v) := by
  have hv (i : Fin 2) : ∀ᶠ s : ℝ in 𝓝 0, |s * scaled t v i| < 1/4 :=
    (continuousAt_id.mul continuousAt_const).abs.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [hv 0, hv 1] with s hx hy
  have he : (![√t * (s * scaled t v 0), s * scaled t v 1] : Fast) = s • v := by
    have := sqrt_pos.mpr ht
    ext i; fin_cases i <;> simp [scaled]
    field_simp
  have h₁ := projectors ht ht' hx hy true
  have h₂ := projectors ht ht' hx hy false
  simp only [raw, he, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
  have hq : (![s * scaled t v 0, s * scaled t v 1] : Fast) = s • scaled t v := by
    ext i; fin_cases i <;> rfl
  have h := combine ht ht' hx hy
  rw [hq] at h
  simp only [Prod.smul_mk, smul_zero, h₁, h₂, B, Pi.smul_apply, smul_eq_mul, mul_zero]
  linear_combination t/2 * (1/K (s * scaled t v 0) + t/K (s * scaled t v 1)) * h

end SpatialKAM.RPS.Mixed
