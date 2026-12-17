module

public import ThreeBody.CellCheck
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single stability estimate on any forward arc, with no time cells. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power
open Set Cells

def S (t : ℝ) := 1+2*t
private def W (t : ℝ) := Real.exp (12*(t/S t))

variable {t T : ℝ}
theorem sp (ht : 0 ≤ t) : 0 < S t := by unfold S; positivity

private theorem dw (ht : 0 ≤ t) : HasDerivAt W (12*W t/S t^2) t := by
  apply ((((hasDerivAt_id' t).fun_div (line_deriv 1 2 t) (sp ht).ne').const_mul 12).exp).congr_deriv
  unfold W S
  ring

private theorem weight (ht : 0 ≤ t) : 1 ≤ W t ∧ W t ≤ 4096 := by
  have h : t/S t ≤ 1/2 := (div_le_iff₀ (sp ht)).mpr (by unfold S; linarith)
  refine ⟨Real.one_le_exp (by unfold S; positivity),?_⟩
  calc
    W t ≤ Real.exp ((12:ℕ)*(1/2:ℝ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
    _ = Real.exp (1/2)^12 := Real.exp_nat_mul _ _
    _ ≤ (2:ℝ)^12 := pow_le_pow_left₀ (Real.exp_pos _).le
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)) _
    _ = 4096 := by norm_num

theorem growOn {f g u v : ℝ → ℝ} (ht : 0 ≤ t)
    (df : ∀ s ∈ Icc 0 t, HasDerivAt f (u s) s) (dg : ∀ s ∈ Icc 0 t, HasDerivAt g (v s) s)
    (zero : f 0 = 0) (start : 0 ≤ g 0)
    (bound : ∀ s ∈ Icc 0 t, |u s| ≤ v s) : |f t| ≤ g t := by
  have aux {a b : ℝ → ℝ} (da : ∀ s ∈ Icc 0 t, HasDerivAt a (b s) s)
      (hb : ∀ s ∈ Icc 0 t, 0 ≤ b s) : a 0 ≤ a t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs => (da s hs).continuousAt.continuousWithinAt)
      (fun s hs => (da s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => hb s (interior_subset hs)) ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have a := aux (fun s hs => (dg s hs).fun_add (df s hs))
    (fun s hs => by linarith [abs_le.mp (bound s hs)])
  have b := aux (fun s hs => (dg s hs).fun_sub (df s hs))
    (fun s hs => by linarith [abs_le.mp (bound s hs)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem grow {f g u v : ℝ → ℝ}
    (df : ∀ s ≥ 0, HasDerivAt f (u s) s) (dg : ∀ s ≥ 0, HasDerivAt g (v s) s)
    (zero : f 0 = 0) (start : 0 ≤ g 0)
    (bound : ∀ s ∈ Icc 0 t, |u s| ≤ v s) (ht : 0 ≤ t) : |f t| ≤ g t :=
  growOn ht (fun s hs => df s hs.1) (fun s hs => dg s hs.1) zero start bound

private theorem displacement {x u : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (dx : ∀ s ≥ 0, HasDerivAt x (u s) s) (hx : x 0 = 0)
    (b : ∀ s ∈ Icc 0 T, |u s| ≤ M*W s) (ht : t ∈ Icc 0 T) :
    |x t| ≤ t*(M*W t) := by
  have mono := increasing (fun _ hs => dw hs)
    (fun s hs => by unfold W; positivity)
  have g := grow dx (fun s _ => line_deriv 0 (M*W t) s) hx (by simp)
    (fun s hs => (b s ⟨hs.1,hs.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (mono hs.1 ht.1 hs.2) hm)) ht.1
  simpa [mul_comm] using g

theorem stable {x y u v a b : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (dx : ∀ t ≥ 0, HasDerivAt x (u t) t) (dy : ∀ t ≥ 0, HasDerivAt y (v t) t)
    (du : ∀ t ≥ 0, HasDerivAt u (a t) t) (dv : ∀ t ≥ 0, HasDerivAt v (b t) t)
    (hx : x 0 = 0) (hy : y 0 = 0) (hu : u 0 = 0) (hv : v 0 = 0)
    (force : ∀ t ≥ 0, ∀ r, |x t| ≤ t*r → |y t| ≤ t*r → 0 ≤ r →
      |a t| ≤ (11*r+d)/S t^2 ∧ |b t| ≤ (11*r+d)/S t^2)
    (ht : 0 ≤ T) : |x T| ≤ T*(d*4096) ∧ |u T| ≤ d*4096 ∧ |v T| ≤ d*4096 := by
  have wp (s : ℝ) : 0 < W s := Real.exp_pos _
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  have cu : ContinuousOn (fun s => max (|u s|/W s) (|v s|/W s)) (Icc 0 T) := by
    intro s hs
    have w := (dw hs.1).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ((du _ hs.1).continuousAt.abs.div w (wp _).ne').max
      ((dv _ hs.1).continuousAt.abs.div w (wp _).ne')
  obtain ⟨s,hs,m⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ cu
  let M := max (|u s|/W s) (|v s|/W s)
  have hm : 0 ≤ M := le_trans (div_nonneg (abs_nonneg _) (wp _).le) (le_max_left _ _)
  have B (z : ℝ) (hz : z ∈ Icc 0 T) : |u z| ≤ M*W z ∧ |v z| ≤ M*W z :=
    ⟨(div_le_iff₀ (wp _)).mp ((le_max_left _ _).trans (m hz)),
     (div_le_iff₀ (wp _)).mp ((le_max_right _ _).trans (m hz))⟩
  have X := fun z hz => displacement hm dx hx (fun _ h => (B _ h).1) (t:=z) hz
  have Y := fun z hz => displacement hm dy hy (fun _ h => (B _ h).2) (t:=z) hz
  let c := (11*M+d)/12
  have pc : 0 ≤ c := by unfold c; positivity
  have A (z : ℝ) (hz : z ∈ Icc 0 s) :
      |a z| ≤ c*(12*W z/S z^2) ∧ |b z| ≤ c*(12*W z/S z^2) := by
    have h : z ∈ Icc 0 T := ⟨hz.1,hz.2.trans hs.2⟩
    have f := force z h.1 _ (X z h) (Y z h) (mul_nonneg hm (wp z).le)
    have e : (11*(M*W z)+d)/S z^2 ≤ c*(12*W z/S z^2) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold c
      nlinarith [(weight h.1).1]
    exact ⟨f.1.trans e,f.2.trans e⟩
  have mc : M ≤ c := max_le
    ((div_le_iff₀ (wp _)).mpr (grow du (fun _ h => (dw h).const_mul c) hu
      (mul_nonneg pc (wp _).le) (fun _ h => (A _ h).1) hs.1))
    ((div_le_iff₀ (wp _)).mpr (grow dv (fun _ h => (dw h).const_mul c) hv
      (mul_nonneg pc (wp _).le) (fun _ h => (A _ h).2) hs.1))
  have bT : M*W T ≤ d*4096 :=
    mul_le_mul (by unfold c at mc; linarith) (weight ht).2 (wp _).le hd
  have vT := B T ⟨ht,le_rfl⟩
  exact ⟨(X T ⟨ht,le_rfl⟩).trans (mul_le_mul_of_nonneg_left bT ht),
    vT.1.trans bT,vT.2.trans bT⟩

theorem flight_floor (f : Flight 1) (ht : 0 ≤ t) : S t ≤ f.x t := by
  have acc (s : ℝ) (hs : 0 ≤ s) :
      -1/(1+s)^2 ≤ fx 1 (f.x s) (f.y s) := by
    have x := (f.xb s hs).1
    have y := f.yb s hs
    have a : f.x s ≤ leg (f.x s) (f.y s) := Real.le_sqrt_of_sq_le (by nlinarith)
    have b : 2*(1+s)^2 ≤ leg (f.x s) (f.y s)^2 := by
      rw [leg,Real.sq_sqrt (by positivity)]
      nlinarith
    have pl : 0 < leg (f.x s) (f.y s) := by linarith
    have i : f.x s / leg (f.x s) (f.y s)^3 ≤ 1/(2*(1+s)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul a b (by positivity) pl.le]
    have j : 1/(4*f.x s^2) ≤ 1/(2*(1+s)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    unfold fx
    rw [neg_div,neg_div,one_mul]
    linarith [show 1/(2*(1+s)^2) = (1/(1+s)^2)/2 by field_simp]
  exact compare (fun s _ => line_deriv 1 2 s) f.dx (by simp [f.x0,S])
    (fun s hs => by
      have l := velocity_bounds (b:=1) zero_le_one f.du (fun z hz =>
        ⟨acc z hz,(force_bounds one_pos (by positivity : 0 < 1+z)
          (f.xb z hz).1 (by linarith [f.yb z hz])).1.2.trans
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩) hs
      linarith [f.u0]) ht

end ThreeBody.Escape.Power
